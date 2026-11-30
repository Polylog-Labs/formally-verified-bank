import Bank.History

namespace Bank

def fresh (token : Address) (reserves : Nat) : World :=
  ⟨put (fun _ => 0) 0 (token.zeroExtend 256), reserves⟩

def imageWords (image : Image) : List Word :=
  (List.range ((image.size+31)/32)).map fun j =>
    BitVec.ofNat 256 (image.read (32*j) (min 32 (image.size-32*j)))

private theorem clean_address (a : Address) :
    (a.zeroExtend 256 &&& BitVec.ofNat 256 (2^160-1)) = a.zeroExtend 256 := by
  change a.setWidth 256 &&& (BitVec.allOnes 160).setWidth 256 = _
  rw [← BitVec.setWidth_and, BitVec.and_allOnes]

/-- From fresh EVM storage the real creation image initializes the configured
asset and returns the exact bytes subjected to the runtime proofs. -/
theorem deploys_bank (i : Inputs) (token : Address) (policy : Call → Reply)
    (free : i.store = fun _ => 0) (arg : i.arg = token.zeroExtend 256) (value : i.value = 0) :
    (execute creation (deployContext creation)).interpret i policy =
    .ok (fresh token 0).store [] runtime.size (imageWords runtime) := by
  rw [Paths.constructor_paths]
  simp only [Paths.constructor, Paths.mask, Tree.interpret, W.eval, Op.apply, free, arg, value,
    BitVec.ofNat_eq_ofNat, if_true, clean_address, BitVec.sub_self, applyWrites, BitVec.and_zero, BitVec.zero_or,
    List.map_nil, fresh, Paths.runtimeWords, imageWords, List.map_map]
  rfl

private theorem fresh_observation_on (hash : Word → Word → Word) (users : Address → Bool)
    (layout : LayoutOn hash users) (token : Address) (r : Nat) :
    observeOn users hash (fresh token r) = initial r := by
  simp only [observeOn, observe, fresh, initial, put, if_neg (by decide : (2 : Word) ≠ 0),
    Ledger.mk.injEq, and_true]
  constructor
  case right => rfl
  funext u
  by_cases hu : users u
  · simp only [hu, if_true, if_neg (layout.apart u hu 0 (by decide))]
    rfl
  · simp [hu]

theorem fresh_observation (hash : Word → Word → Word) (layout : Layout hash) (token : Address) (r : Nat) :
    observe hash (fresh token r) = initial r := by
  simpa using fresh_observation_on hash _ (layout.on (fun _ => true)) token r

/-- Membership in the finite set of callers of this particular history. -/
def participated {bank : Address} (events : List (Event bank)) (u : Address) : Bool :=
  (events.filterMap Event.caller?).contains u

/-- Conservation over distinct participants and solvency, assuming separation
only for their storage entries. The projection gives unobserved accounts zero
weight in the sum. It makes no claim about reads at their storage keys. -/
theorem participants_safe (hash : Word → Word → Word) (bank token : Address)
    (prefunding : Word) (events : List (Event bank)) (layout : LayoutOn hash (participated events)) :
    ∃ last, events.foldlM (advance hash bank) (fresh token prefunding.toNat) = some last ∧
      mass (observeOn (participated events) hash last) = (last.store 2).toNat ∧
      (last.store 2).toNat ≤ last.reserves := by
  apply history_safe_on hash _ layout
  · intro e he u hu
    exact List.contains_iff_mem.mpr (List.mem_filterMap.mpr ⟨e, he, hu⟩)
  · rw [fresh_observation_on _ _ layout]
    exact initial_invariant _

/-- Solvency and exact conservation after any finite history starting at deployment. -/
theorem bank_always_safe (hash : Word → Word → Word) (layout : Layout hash) (bank token : Address)
    (prefunding : Word) (events : List (Event bank)) :
    ∃ last, events.foldlM (advance hash bank) (fresh token prefunding.toNat) = some last ∧
      mass (observe hash last) = (observe hash last).total ∧ (observe hash last).total ≤ last.reserves := by
  apply history_safe _ layout
  rw [fresh_observation _ layout]
  exact initial_invariant _

end Bank
