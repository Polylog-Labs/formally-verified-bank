import Bank.Spec

namespace Bank

structure Ledger where
  balances : Address → Nat
  total : Nat
  reserves : Nat

def initial (reserves : Nat := 0) : Ledger := ⟨fun _ => 0, 0, reserves⟩

def replace {α : Type} [DecidableEq α] (f : α → Nat) (k : α) (v : Nat) :=
  fun x => if x = k then v else f x

/-- Preconditions are checked by the caller before committing this transition. -/
def commit (k : Method) (s : Ledger) (u : Address) (a : Nat) : Ledger :=
  ⟨replace s.balances u (adjust k (s.balances u) a), adjust k s.total a, adjust k s.reserves a⟩

def reserveOK (k : Method) (r a : Nat) : Prop :=
  match k with
  | .deposit => r+a < limit
  | .withdraw => a ≤ r

instance (k : Method) (r a : Nat) : Decidable (reserveOK k r a) := by
  cases k <;> unfold reserveOK <;> infer_instance

def step (k : Method) (s : Ledger) (u : Address) (a : Nat) (allowed : Bool) : Ledger :=
  if allowed ∧ fits k (s.balances u) s.total a ∧ reserveOK k s.reserves a
  then commit k s u a else s

/-- Ordinary finite sum over the first n natural-number indices. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBelow f n + f n

def mass (s : Ledger) := sumBelow (fun j => s.balances (BitVec.ofNat 160 j)) (2^160)
def Invariant (s : Ledger) := mass s = s.total ∧ s.total ≤ s.reserves

private theorem sum_zero (n : Nat) : sumBelow (fun _ => 0) n = 0 := by
  induction n <;> simp_all [sumBelow]

theorem initial_invariant (r : Nat) : Invariant (initial r) := by
  simp [Invariant, mass, initial, sum_zero]

private theorem sum_replace (f : Address → Nat) (u : Address) (v n : Nat) (hn : n ≤ 2^160) :
    sumBelow (fun j => replace f u v (BitVec.ofNat 160 j)) n + (if u.toNat < n then f u else 0)
    = sumBelow (fun j => f (BitVec.ofNat 160 j)) n + (if u.toNat < n then v else 0) := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    have hn' : n < 2^160 := by omega
    specialize ih (by omega)
    have eq : BitVec.ofNat 160 n = u ↔ n = u.toNat := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn']
    simp only [sumBelow]
    by_cases h : n = u.toNat
    · have hu := eq.mpr h
      have hlo : ¬ u.toNat < n := by omega
      have hhi : u.toNat < n+1 := by omega
      simp only [hlo, hhi, if_false, if_true, Nat.add_zero] at ih ⊢
      simp only [hu, replace, if_true] at *
      omega
    · have hu := mt eq.mp h
      have same : u.toNat < n+1 ↔ u.toNat < n := by omega
      simp only [replace, hu, if_false, same] at *
      omega

theorem commit_correct (k : Method) (s : Ledger) (u : Address) (a : Nat) :
    (commit k s u a).balances u = adjust k (s.balances u) a := by simp [commit, replace]

theorem isolation (k : Method) (s : Ledger) (u v : Address) (a : Nat) (h : v ≠ u) :
    (commit k s u a).balances v = s.balances v := by simp [commit, replace, h]

theorem cannot_overdraw (s : Ledger) (u : Address) (a : Nat) (ok : Bool) (h : s.balances u < a) :
    step .withdraw s u a ok = s := by simp [step, fits, Nat.not_le.mpr h]

theorem commit_preserves (k : Method) (s : Ledger) (u : Address) (a : Nat)
    (inv : Invariant s) (h : fits k (s.balances u) s.total a) (r : reserveOK k s.reserves a) :
    Invariant (commit k s u a) := by
  have hm := sum_replace s.balances u (adjust k (s.balances u) a) (2^160) (Nat.le_refl _)
  simp only [u.isLt, if_true] at hm
  obtain ⟨hc, hs⟩ := inv
  change mass (commit k s u a) + s.balances u = mass s + adjust k (s.balances u) a at hm
  cases k <;> simp only [Invariant, commit, adjust, fits, reserveOK] at * <;> constructor <;> omega

theorem step_preserves (k : Method) (s : Ledger) (u : Address) (a : Nat) (ok : Bool)
    (h : Invariant s) : Invariant (step k s u a ok) := by
  unfold step
  split
  · exact commit_preserves _ _ _ _ h ‹_ ∧ _ ∧ _›.2.1 ‹_ ∧ _ ∧ _›.2.2
  · exact h

theorem round_trip (s : Ledger) (u : Address) (a : Nat) :
    commit .withdraw (commit .deposit s u a) u a = s := by
  cases s with
  | mk b t r =>
    simp [commit, replace, adjust]
    funext x
    by_cases hx : x = u <;> simp [replace, hx]

/-- When the deposit fits and the token approves both transfers, the public
ledger steps return the original state, including any pre-existing surplus. -/
theorem step_round_trip (s : Ledger) (u : Address) (a : Nat)
    (h : fits .deposit (s.balances u) s.total a) (r : reserveOK .deposit s.reserves a) :
    step .withdraw (step .deposit s u a true) u a true = s := by
  have funds : fits .withdraw ((commit .deposit s u a).balances u) (commit .deposit s u a).total a := by
    simp [fits, commit, replace, adjust]
  have liquid : reserveOK .withdraw (commit .deposit s u a).reserves a := by
    simp [reserveOK, commit, adjust]
  simp only [step, h, r, funds, liquid, and_self, if_true, round_trip]

end Bank
