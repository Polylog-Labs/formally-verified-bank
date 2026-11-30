import Std

namespace Bank

abbrev Word := BitVec 256
abbrev Address := BitVec 160
abbrev Storage := Word → Word

def put (s : Storage) (k v : Word) : Storage := fun i => if i = k then v else s i

structure Image where
  size : Nat
  data : Nat
  deriving Repr

def Image.read (c : Image) (off n : Nat) : Nat :=
  let avail := min n (c.size - off)
  ((c.data >>> (8 * (c.size - off - avail))) % (256 ^ avail)) <<< (8 * (n - avail))

structure Inputs where
  caller : Address
  self : Address
  value : Word
  gas : Word
  arg : Word
  store : Storage
  hash : Word → Word → Word
  dataLength : Word := 0
  firstWord : Word := 0

inductive Op where
  | add | sub | lt | gt | slt | eq | band | bor | shl | shr
  deriving DecidableEq, Repr

def flag (p : Bool) : Word := if p then 1 else 0

def Op.apply : Op → Word → Word → Word
  | .add, a, b => a+b
  | .sub, a, b => a-b
  | .lt, a, b => flag (a < b)
  | .gt, a, b => flag (b < a)
  | .slt, a, b => flag (a.slt b)
  | .eq, a, b => flag (a == b)
  | .band, a, b => a &&& b
  | .bor, a, b => a ||| b
  | .shl, a, b => b <<< a.toNat
  | .shr, a, b => b >>> a.toNat

/-- Expressions left over when evaluating an instruction on symbolic inputs. -/
inductive W where
  | num (w : Word)
  | caller | self | value | gas | arg | dataLength | firstWord
  | head (selector : BitVec 32)
  | bin (op : Op) (a b : W)
  | hash (a b : W)
  | load (k : W)
  | pick (key loc new old : W)
  deriving DecidableEq, Repr

instance (n : Nat) : OfNat W n := ⟨.num (BitVec.ofNat 256 n)⟩

def W.eval (i : Inputs) : W → Word
  | .num w => w
  | .caller => i.caller.zeroExtend 256
  | .self => i.self.zeroExtend 256
  | .value => i.value
  | .dataLength => i.dataLength
  | .firstWord => i.firstWord
  | .gas => i.gas
  | .arg => i.arg
  | .head sel => (sel.zeroExtend 256 <<< 224) ||| (i.arg >>> 32)
  | .bin op a b => op.apply (a.eval i) (b.eval i)
  | .hash a b => i.hash (a.eval i) (b.eval i)
  | .load k => i.store (k.eval i)
  | .pick k l v old => if k.eval i = l.eval i then v.eval i else old.eval i

def mkOp (op : Op) (a b : W) : W :=
  match a, b with
  | .num x, .num y => .num (op.apply x y)
  | .num x, .head s =>
    if op = .shr ∧ x = 224 then .num (s.zeroExtend 256) else .bin op a b
  | _, _ => .bin op a b

theorem eval_calc (i : Inputs) (op : Op) (a b : W) :
    (mkOp op a b).eval i = op.apply (a.eval i) (b.eval i) := by
  unfold mkOp
  split <;> try rfl
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    simp only [W.eval, Op.apply]
    rw [show (224 : Word).toNat = 224 from rfl]
    rw [BitVec.ushiftRight_or_distrib, ← BitVec.shiftRight_add, BitVec.ushiftRight_eq_zero (x := i.arg) (n := 32+224) (by decide), BitVec.or_zero]
    ext j hj
    simp [BitVec.getElem_ushiftRight, hj]
    intro h
    by_cases hjj : 32 ≤ j
    · simp [BitVec.getLsbD_of_ge _ _ hjj] at h
    · omega
  · rfl

abbrev Writes := List (W × W)

def readStore (k : W) : Writes → W
  | [] => .load k
  | (l,v)::xs =>
    if k = l then v else
    match k, l with
    | .num _, .num _ => readStore k xs
    | _, _ => .pick k l v (readStore k xs)

def applyWrites (i : Inputs) : Writes → Storage
  | [] => i.store
  | (k,v)::xs => put (applyWrites i xs) (k.eval i) (v.eval i)

theorem eval_readStore (i : Inputs) (k : W) (ws : Writes) :
    (readStore k ws).eval i = applyWrites i ws (k.eval i) := by
  induction ws with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨l,v⟩ := p
    unfold readStore applyWrites
    split
    · rename_i h
      simp [h, put]
    · rename_i h
      split
      · simp only [W.num.injEq] at h
        simpa [W.eval, put, h] using ih
      · simp [W.eval, put, ih]

end Bank
