import Bank.Words

/-! A staged, gas-abstracted EVM interpreter. Stack words can contain variables.
Static offsets select instructions and memory slices. Dynamic conditions produce
both branches. An unsupported case is always a distinct `stuck` leaf. -/
namespace Bank

abbrev Memory := Nat → Nat → Option W
def zeroMem : Memory := fun _ _ => some 0

def cut (width : Nat) (v : W) : Memory := fun off n =>
  if n = 0 then some 0 else if off = 0 ∧ n = width then some v else
    some (mkOp .band (.num (BitVec.ofNat 256 (256^n-1)))
      (mkOp .shr (.num (BitVec.ofNat 256 (8*(width-off-n)))) v))

/-- Replace one byte interval. A partially overlapping read concatenates the
unchanged prefix, the replacement bytes, and the unchanged suffix. -/
def copy (m : Memory) (dst size : Nat) (src : Memory) : Memory := fun off n =>
  if n = 0 then some 0
  else if off+n ≤ dst ∨ dst+size ≤ off then m off n
  else if dst ≤ off ∧ off+n ≤ dst+size then src (off-dst) n
  else do
    let left := min n (dst-off)
    let mid := min (n-left) (dst+size-(off+left))
    let right := n-left-mid
    let a ← m off left
    let b ← src (off+left-dst) mid
    let c ← m (off+left+mid) right
    return mkOp .bor (mkOp .bor (mkOp .shl (.num (BitVec.ofNat 256 (8*(mid+right)))) a)
      (mkOp .shl (.num (BitVec.ofNat 256 (8*right))) b)) c

def chunks (m : Memory) (off len : Nat) : Option (List W) :=
  (List.range ((len+31)/32)).mapM fun i => m (off+32*i) (min 32 (len-32*i))

structure Message where
  target : W
  value : W
  size : Nat
  selector : W
  args : List W
  deriving DecidableEq, Repr

inductive Tree where
  | ok (writes : Writes) (calls : List Message) (size : Nat) (output : List W)
  | revert | stuck
  | branch (test : W) (zero nonzero : Tree)
  | call (msg : Message) (yes no reverted : Tree)
  deriving DecidableEq, Repr

structure Context where
  dataSize : W
  calldata : Memory
  codeSize : Nat
  codeRead : Memory

structure Frame where
  stack : List W := []
  mem : Memory := zeroMem
  writes : Writes := []
  calls : List Message := []
  retSize : Nat := 0
  ret : Memory := zeroMem

/-- Decode once, skipping PUSH payloads. Only instruction boundaries can be
jump destinations. Bytes beyond the image are zero as in EVM code reads. -/
def decode (c : Image) : Array (Option (Nat × Word)) := Id.run do
  let mut tab := Array.replicate c.size none
  let mut pc := 0
  for _ in [:c.size] do
    if pc ≥ c.size then break
    let op := c.read pc 1
    let n := if 0x60 ≤ op && op ≤ 0x7f then op-0x5f else 0
    tab := tab.set! pc (some (op, BitVec.ofNat 256 (c.read (pc+1) n)))
    pc := pc+1+n
  return tab

def run (code : Array (Option (Nat × Word))) (e : Context) : Nat → Nat → Frame → Tree
  | 0, _, _ => .stuck
  | fuel+1, pc, s => Id.run do
    if s.stack.length > 1024 then return .stuck
    let some (op, imm) := (code[pc]?).join | return .stuck
    let go := run code e fuel
    let next := go (pc+1)
    let stack := fun xs => next { s with stack := xs }
    let jump := fun (d : W) f => match d with
      | .num k => if (code[k.toNat]?).join == some (0x5b, 0) then go k.toNat f else .stuck
      | _ => .stuck
    if 0x5f ≤ op && op ≤ 0x7f then
      return go (pc+1+(op-0x5f)) { s with stack := .num imm :: s.stack }
    if 0x80 ≤ op && op ≤ 0x8f then
      let some v := s.stack[op-0x80]? | return .stuck
      return stack (v :: s.stack)
    if 0x90 ≤ op && op ≤ 0x9f then
      let a::xs := s.stack | return .stuck
      let some b := xs[op-0x90]? | return .stuck
      return stack (b :: xs.set (op-0x90) a)
    let binary := fun o => match s.stack with
      | a::b::xs => stack (mkOp o a b :: xs)
      | _ => .stuck
    match op, s.stack with
    | 0x00, _ => return .ok s.writes s.calls.reverse 0 []
    | 0x01, _ => return binary .add
    | 0x03, _ => return binary .sub
    | 0x10, _ => return binary .lt
    | 0x11, _ => return binary .gt
    | 0x12, _ => return binary .slt
    | 0x14, _ => return binary .eq
    | 0x15, a::xs => return stack (mkOp .eq a 0 :: xs)
    | 0x16, _ => return binary .band
    | 0x17, _ => return binary .bor
    | 0x19, .num a::xs => return stack (.num (~~~a) :: xs)
    | 0x1b, _ => return binary .shl
    | 0x1c, _ => return binary .shr
    | 0x20, .num a::.num n::xs =>
      if n != 64 then return .stuck
      let some x := s.mem a.toNat 32 | return .stuck
      let some y := s.mem (a.toNat+32) 32 | return .stuck
      return stack (.hash x y :: xs)
    | 0x30, xs => return stack (.self :: xs)
    | 0x33, xs => return stack (.caller :: xs)
    | 0x34, xs => return stack (.value :: xs)
    | 0x35, .num a::xs =>
      let some v := e.calldata a.toNat 32 | return .stuck
      return stack (v::xs)
    | 0x36, xs => return stack (e.dataSize::xs)
    | 0x38, xs => return stack (.num (BitVec.ofNat 256 e.codeSize)::xs)
    | 0x39, .num a::.num b::.num n::xs =>
      return next { s with stack := xs, mem := copy s.mem a.toNat n.toNat
                                                 (fun i l => e.codeRead (b.toNat+i) l) }
    | 0x3d, xs => return stack (.num (BitVec.ofNat 256 s.retSize)::xs)
    | 0x3e, .num a::.num b::.num n::xs =>
      if b.toNat+n.toNat > s.retSize then return .stuck
      return next { s with stack := xs, mem := copy s.mem a.toNat n.toNat (fun i l => s.ret (b.toNat+i) l) }
    | 0x50, _::xs => return stack xs
    | 0x51, .num a::xs =>
      let some v := s.mem a.toNat 32 | return .stuck
      return stack (v::xs)
    | 0x52, .num a::v::xs => return next { s with stack := xs, mem := copy s.mem a.toNat 32 (cut 32 v) }
    | 0x54, k::xs => return stack (readStore k s.writes :: xs)
    | 0x55, k::v::xs => return next { s with stack := xs, writes := (k,v)::s.writes }
    | 0x56, d::xs => return jump d { s with stack := xs }
    | 0x57, d::v::xs =>
      match v with
      | .num a => if a = 0 then return stack xs else return jump d {s with stack := xs}
      | _ => return .branch v (stack xs) (jump d {s with stack := xs})
    | 0x5a, xs => return stack (.gas :: xs)
    | 0x5b, _ => return next s
    | 0xf1, _gas::to::v::.num a::.num n::.num b::.num k::xs =>
      let some sel := s.mem a.toNat (min n.toNat 4) | return .stuck
      let some args := chunks s.mem (a.toNat+4) (n.toNat-4) | return .stuck
      let msg := Message.mk to v n.toNat sel args
      let resume := fun success size word =>
        let data := cut 32 word
        next { s with stack := success::xs, calls := msg::s.calls, retSize := size,
                      ret := data, mem := copy s.mem b.toNat (min k.toNat size) data }
      return .call msg (resume 1 32 1) (resume 1 32 0) (resume 0 0 0)
    | 0xf3, .num a::.num n::_ =>
      let some out := chunks s.mem a.toNat n.toNat | return .stuck
      return .ok s.writes s.calls.reverse n.toNat out
    | 0xfd, _::_::_ => return .revert
    | _, _ => return .stuck

/-- These are the two ABI word reads supported by the canonical call interface. -/
def abi (c : Image) (selector : BitVec 32) (hasArg : Bool) : Context :=
  ⟨if hasArg then 36 else 4, fun off n =>
    if off = 0 ∧ n = 32 then
      some (if hasArg then .head selector else .num (selector.zeroExtend 256 <<< 224))
    else if off = 4 ∧ n = 32 ∧ hasArg then some .arg else none,
    c.size, fun i n => some (.num (BitVec.ofNat 256 (c.read i n)))⟩

/-- Arbitrary calldata, represented by its length and the only two 32-byte
loads the runtime performs. Quantifying over independent words also covers
all consistent, zero-padded byte strings. -/
def rawABI (c : Image) : Context :=
  ⟨.dataLength, fun off n =>
    if n = 32 ∧ off = 0 then some .firstWord
    else if n = 32 ∧ off = 4 then some .arg else none,
    c.size, fun i n => some (.num (BitVec.ofNat 256 (c.read i n)))⟩

def execute (c : Image) (ctx : Context) := run (decode c) ctx 300 0 {}

end Bank

namespace Bank
/-- The constructor's address word follows the creation image in code space. -/
def deployContext (c : Image) : Context :=
  ⟨0, zeroMem, c.size+32, copy (fun i n => some (.num (BitVec.ofNat 256 (c.read i n))))
                                  c.size 32 (cut 32 .arg)⟩
end Bank
