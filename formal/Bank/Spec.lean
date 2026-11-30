import Bank.Words

namespace Bank

inductive Method where | deposit | withdraw
  deriving DecidableEq, Repr

def Method.selector : Method → BitVec 32
  | .deposit => 0xb6b55f25
  | .withdraw => 0x2e1a7d4d

structure Call where
  target : Address
  value : Word
  size : Nat
  selector : Word
  args : List Word
  deriving DecidableEq, Repr

inductive Reply where | yes | no | reverted
  deriving DecidableEq, Repr

inductive Outcome where
  | ok (store : Storage) (calls : List Call) (size : Nat) (output : List Word)
  | revert | stuck

def key (i : Inputs) (u : Address) := i.hash (u.zeroExtend 256) 1

/-- The only cryptographic premise: distinct users' mapping entries are
disjoint and none overlaps a scalar the contract reads or writes. -/
structure Layout (hash : Word → Word → Word) : Prop where
  unique : ∀ u v : Address, hash (u.zeroExtend 256) 1 = hash (v.zeroExtend 256) 1 → u = v
  apart : ∀ u : Address, ∀ k ∈ ([0,2,3] : List Word), hash (u.zeroExtend 256) 1 ≠ k

def asset (s : Storage) : Address := (s 0).truncate 160

def request (k : Method) (i : Inputs) : Call :=
  match k with
  | .deposit => ⟨asset i.store, 0, 100, 0x23b872dd,
                   [i.caller.zeroExtend 256, i.self.zeroExtend 256, i.arg]⟩
  | .withdraw => ⟨asset i.store, 0, 68, 0xa9059cbb, [i.caller.zeroExtend 256, i.arg]⟩

def limit := 2^256

/-- Mathematical acceptance conditions, stated using unbounded natural numbers. -/
def fits (k : Method) (balance total amount : Nat) : Prop :=
  match k with
  | .deposit => balance+amount < limit ∧ total+amount < limit
  | .withdraw => amount ≤ balance ∧ amount ≤ total

instance (k : Method) (b t a : Nat) : Decidable (fits k b t a) := by
  cases k <;> unfold fits <;> infer_instance

def adjust (k : Method) (x a : Nat) := match k with
  | .deposit => x+a
  | .withdraw => x-a

/-- Observable specification at the transaction boundary. All storage outside
the caller's entry and the total is framed by functional updates. -/
def specification (k : Method) (i : Inputs) (token : Call → Reply) : Outcome :=
  let slot := key i i.caller
  let b := (i.store slot).toNat
  let t := (i.store 2).toNat
  let a := i.arg.toNat
  if i.value = 0 ∧ i.store 3 = 0 ∧ fits k b t a ∧ token (request k i) = .yes then
    .ok (put (put i.store slot (BitVec.ofNat 256 (adjust k b a))) 2
                    (BitVec.ofNat 256 (adjust k t a))) [request k i] 0 []
  else .revert

end Bank
