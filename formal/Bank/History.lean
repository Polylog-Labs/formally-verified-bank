import Bank.Refinement
import Bank.Ledger

namespace Bank

structure World where
  store : Storage
  reserves : Nat

def observe (hash : Word → Word → Word) (w : World) : Ledger :=
  ⟨fun u => (w.store (hash (u.zeroExtend 256) 1)).toNat, (w.store 2).toNat, w.reserves⟩

/-- Project balances for the accounts under observation. Each address counts
once, regardless of the number of times it appears in the history. -/
def observeOn (users : Address → Bool) (hash : Word → Word → Word) (w : World) : Ledger :=
  { observe hash w with balances := fun u => if users u then (observe hash w).balances u else 0 }

@[simp] theorem observeOn_all (hash : Word → Word → Word) (w : World) :
    observeOn (fun _ => true) hash w = observe hash w := rfl

/-- Reserve movement is decoded from the actual outgoing CALL. External wallet
balances and allowances are summarized by the token's independent reply. -/
def settle (token bank : Address) (r : Nat) (c : Call) : Option Nat := do
  guard (c.target = token ∧ c.value = 0)
  match c.args with
  | [from_, to, n] =>
    guard (c.selector = 0x23b872dd ∧ c.size = 100 ∧ to = bank.zeroExtend 256 ∧ from_ ≠ to)
    guard (r+n.toNat < limit)
    return r+n.toNat
  | [to, n] =>
    guard (c.selector = 0xa9059cbb ∧ c.size = 68 ∧ to ≠ bank.zeroExtend 256)
    guard (n.toNat ≤ r)
    return r-n.toNat
  | _ => none

private theorem settle_request (k : Method) (i : Inputs) (r : Nat) (user : i.caller ≠ i.self) :
    settle (asset i.store) i.self r (request k i) =
      if reserveOK k r i.arg.toNat then some (adjust k r i.arg.toNat) else none := by
  have distinct : i.caller.zeroExtend 256 ≠ i.self.zeroExtend 256 := by
    intro h
    apply user
    simpa using congrArg (BitVec.setWidth 160) h
  cases k <;> simp [settle, guard, request, reserveOK, adjust, distinct] <;>
    split <;> simp_all

def reply (i : Inputs) (r : Nat) (policy : Call → Reply) (m : Call) :=
  if (settle (asset i.store) i.self r m).isSome then policy m else .reverted

/-- Apply only the calls returned by a committed frame. A reverted frame
restores both parties' pre-state. A stuck interpretation stays observable. -/
def transaction (k : Method) (i : Inputs) (r : Nat) (policy : Call → Reply) : Option World :=
  match runMethod k i (reply i r policy) with
  | .revert => some ⟨i.store,r⟩
  | .stuck => none
  | .ok store calls _ _ => do
    let reserves ← calls.foldlM (settle (asset i.store) i.self) r
    return ⟨store,reserves⟩

private theorem bounded_adjust (k : Method) (x t a : Word)
    (h : fits k x.toNat t.toNat a.toNat) :
    adjust k x.toNat a.toNat < limit ∧ adjust k t.toNat a.toNat < limit := by
  cases k
  · exact h
  · have hx := x.isLt
    have ht := t.isLt
    simp only [adjust, limit]
    omega

private theorem observe_commit (k : Method) (i : Inputs) (r : Nat)
    (users : Address → Bool) (layout : LayoutOn i.hash users) (member : users i.caller)
    (h : fits k (i.store (key i i.caller)).toNat (i.store 2).toNat i.arg.toNat) :
    let b := adjust k (i.store (key i i.caller)).toNat i.arg.toNat
    let t := adjust k (i.store 2).toNat i.arg.toNat
    observeOn users i.hash ⟨put (put i.store (key i i.caller) (BitVec.ofNat 256 b)) 2
                       (BitVec.ofNat 256 t), adjust k r i.arg.toNat⟩ =
    commit k (observeOn users i.hash ⟨i.store,r⟩) i.caller i.arg.toNat := by
  dsimp only
  obtain ⟨hb, ht⟩ := bounded_adjust _ _ _ _ h
  unfold limit at hb ht
  simp only [observeOn, observe, member, commit, put, if_true, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht, Ledger.mk.injEq, and_self, and_true]
  funext u
  by_cases included : users u
  case neg =>
    have other : u ≠ i.caller := fun eq => included (eq ▸ member)
    simp [included, replace, other]
  have h2 := layout.apart u included 2 (by decide)
  have same : i.hash (u.zeroExtend 256) 1 = key i i.caller ↔ u = i.caller :=
    ⟨layout.unique _ _ included member, fun e => by rw [e]; rfl⟩
  simp only [included, if_true, if_neg h2, same, replace]
  by_cases hu : u = i.caller
  · simp only [hu, if_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    rfl
  · simp only [hu, if_false]

/-- One concrete bytecode invocation commutes with the abstract ledger step. -/
theorem transaction_refines_on (k : Method) (i : Inputs) (r : Nat) (policy : Call → Reply)
    (users : Address → Bool) (layout : LayoutOn i.hash users)
    (member : users i.caller) (user : i.caller ≠ i.self) :
    ∃ next, transaction k i r policy = some next ∧ observeOn users i.hash next =
      step k (observeOn users i.hash ⟨i.store,r⟩) i.caller i.arg.toNat
        (decide (i.value = 0 ∧ i.store 3 = 0 ∧ policy (request k i) = .yes)) := by
  unfold transaction
  rw [bytecode_eq_spec_at _ _ (layout.apart _ member)]
  unfold specification
  simp only [reply, settle_request _ _ _ user]
  by_cases hr : reserveOK k r i.arg.toNat
  · by_cases h : i.value = 0 ∧ i.store 3 = 0 ∧
        fits k (i.store (key i i.caller)).toNat (i.store 2).toNat i.arg.toNat ∧ policy (request k i) = .yes
    · simp only [hr, if_true, Option.isSome_some, h, true_and, step, decide_eq_true_eq,
        observeOn, observe, member, and_true]
      simp only [List.foldlM, settle_request _ _ _ user, hr, if_true, pure, Pure.pure, bind, Option.bind]
      refine ⟨_, rfl, ?_⟩
      split
      · exact observe_commit k i r users layout member h.2.2.1
      · rename_i reject
        exact False.elim (reject h.2.2.1)
    · have reject : ¬ ((i.value = 0 ∧ i.store 3 = 0 ∧ policy (request k i) = .yes) ∧
          fits k (i.store (key i i.caller)).toNat (i.store 2).toNat i.arg.toNat) :=
          fun p => h ⟨p.1.1,p.1.2.1,p.2,p.1.2.2⟩
      simp only [hr, if_true, Option.isSome_some, h, if_false, step, decide_eq_true_eq,
        observeOn, observe, member, and_true]
      exact ⟨_,rfl,(if_neg reject).symm⟩
  · simp [hr, step, observeOn, observe]

theorem transaction_refines (k : Method) (i : Inputs) (r : Nat) (policy : Call → Reply)
    (layout : Layout i.hash) (user : i.caller ≠ i.self) :
    ∃ next, transaction k i r policy = some next ∧ observe i.hash next =
      step k (observe i.hash ⟨i.store,r⟩) i.caller i.arg.toNat
        (decide (i.value = 0 ∧ i.store 3 = 0 ∧ policy (request k i) = .yes)) := by
  simpa using transaction_refines_on k i r policy _ (layout.on (fun _ => true)) rfl user

structure Tx (bank : Address) where
  kind : Method
  user : {u : Address // u ≠ bank}
  amount : Word
  value : Word
  policy : Call → Reply

inductive Event (bank : Address) where
  | invoke (tx : Tx bank)
  | donate (amount : Word)

def advance (hash : Word → Word → Word) (bank : Address) (w : World) : Event bank → Option World
  | .invoke tx => transaction tx.kind ⟨tx.user, bank, tx.value, 0, tx.amount, w.store, hash, 0, 0⟩ w.reserves tx.policy
  | .donate n => some (if w.reserves+n.toNat < limit then {w with reserves := w.reserves+n.toNat} else w)

def Event.caller? {bank : Address} : Event bank → Option Address
  | .invoke tx => some tx.user.val
  | .donate _ => none

theorem history_safe_on (hash : Word → Word → Word) (users : Address → Bool)
    (layout : LayoutOn hash users) (bank : Address)
    (events : List (Event bank)) (covered : ∀ e ∈ events, ∀ u, e.caller? = some u → users u)
    (w : World) (h : Invariant (observeOn users hash w)) :
    ∃ last, events.foldlM (advance hash bank) w = some last ∧ Invariant (observeOn users hash last) := by
  induction events generalizing w with
  | nil => exact ⟨w,rfl,h⟩
  | cons e es ih =>
    suffices one : ∃ next, advance hash bank w e = some next ∧ Invariant (observeOn users hash next) by
      obtain ⟨next, hn, hi⟩ := one
      obtain ⟨last, he, hl⟩ := ih (fun e' he' => covered e' (List.mem_cons_of_mem _ he')) next hi
      exact ⟨last, by simpa [List.foldlM, hn] using he, hl⟩
    cases e with
    | invoke tx =>
      let i : Inputs := ⟨tx.user,bank,tx.value,0,tx.amount,w.store,hash,0,0⟩
      have member := covered _ List.mem_cons_self tx.user.val rfl
      obtain ⟨next,he,hs⟩ :=
        transaction_refines_on tx.kind i w.reserves tx.policy users layout member tx.user.property
      exact ⟨next, he, hs ▸ step_preserves _ _ _ _ _ h⟩
    | donate n =>
      simp only [advance]
      split
      · refine ⟨_,rfl,h.1,?_⟩
        exact Nat.le_trans h.2 (Nat.le_add_right _ _)
      · exact ⟨w,rfl,h⟩

theorem history_safe (hash : Word → Word → Word) (layout : Layout hash) (bank : Address)
    (events : List (Event bank)) (w : World) (h : Invariant (observe hash w)) :
    ∃ last, events.foldlM (advance hash bank) w = some last ∧ Invariant (observe hash last) := by
  simpa using history_safe_on hash _ (layout.on (fun _ => true)) bank events (fun _ _ _ _ => rfl) w h

end Bank
