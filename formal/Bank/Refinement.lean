import Bank.Paths
import Bank.Execution

namespace Bank

private theorem masked (x : Word) :
    ((BitVec.ofNat 256 (2^160-1) &&& x).truncate 160) = x.truncate 160 := by
  change (BitVec.ofNat 256 (2^160-1) &&& x).setWidth 160 = _
  rw [BitVec.setWidth_and]
  exact BitVec.allOnes_and

private theorem overflow (x a : Word) :
    flag (decide (x+a < x)) = 0 ↔ x.toNat+a.toNat < limit := by
  have hx := x.isLt
  have ha := a.isLt
  simp [flag, BitVec.lt_def, BitVec.toNat_add, limit]
  omega

private theorem underflow (x a : Word) :
    flag (decide (x < x-a)) = 0 ↔ a.toNat ≤ x.toNat := by
  have hx := x.isLt
  have ha := a.isLt
  simp [flag, BitVec.lt_def, BitVec.toNat_sub]
  omega

private theorem enough (x a : Word) :
    flag (decide (x < a)) = 0#256 ↔ a.toNat ≤ x.toNat := by
  simp [flag, BitVec.lt_def]

private theorem sub_nat (x a : Word) (h : a.toNat ≤ x.toNat) :
    x-a = BitVec.ofNat 256 (x.toNat-a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem unlock (s : Storage) (k b t : Word) (hk : k ≠ 3#256) (h : s 3#256 = 0#256) :
    put (put (put (put s 3#256 1#256) k b) 2#256 t) 3#256 0#256 = put (put s k b) 2#256 t := by
  funext x
  by_cases hx : x = 3#256
  · subst x
    simp only [put, if_true, if_neg (by decide : (3#256 : Word) ≠ 2#256), if_neg (Ne.symm hk), h]
  · simp only [put, if_neg hx]

theorem read_other (s : Storage) (k v x : Word) (h : x ≠ k) : put s k v x = s x := if_neg h

/-- For every caller, amount, raw storage, call value and token reply function,
the computed EVM outcome equals the independently stated bank transition. -/
theorem bytecode_eq_spec_at (k : Method) (i : Inputs) (apart : Apart i.hash i.caller)
    (token : Call → Reply) : runMethod k i token = specification k i token := by
  let loc := i.hash (i.caller.zeroExtend 256) 1#256
  have h3 : loc ≠ 3#256 := apart 3 (by decide)
  have h2 : 2#256 ≠ loc := Ne.symm (apart 2 (by decide))
  have h0 : 0#256 ≠ loc := Ne.symm (apart 0 (by decide))
  have r3 := read_other i.store 3#256 1#256 loc h3
  have r2 := fun (v : Word) => read_other (put i.store 3#256 1#256) loc v 2#256 h2
  have r0 := fun (v : Word) => read_other (put i.store 3#256 1#256) loc v 0#256 h0
  dsimp only [loc] at r3 r2 r0 h3
  cases k <;> unfold runMethod Method.selector
  · rw [Paths.deposit_paths]
    simp only [Paths.deposit, Paths.beforeCall, Paths.checked, Paths.transferFrom, Paths.slot,
      Paths.locked, Paths.mask, Tree.interpret, Message.interpret, eval_readStore, applyWrites,
      W.eval, Op.apply, masked, List.map_cons, List.map_nil, specification, fits, adjust, request,
      key, asset]
    simp only [r3, r2, read_other i.store 3#256 1#256 2#256 (by decide),
      overflow, BitVec.ofNat_add, BitVec.ofNat_toNat]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.setWidth_eq]
    cases hr : token (request .deposit i) <;> simp only [request, asset, BitVec.ofNat_eq_ofNat] at hr <;>
      simp only [hr, reduceCtorEq, and_false, if_false, and_true]
    all_goals by_cases hv : i.value = 0#256 <;> simp only [hv, true_and, false_and, if_true, if_false]
    all_goals by_cases hg : i.store 3#256 = 0#256 <;> simp only [hg, true_and, false_and, if_true, if_false]
    all_goals try rw [unlock _ _ _ _ h3 (by assumption)]
    all_goals by_cases hb : (i.store loc).toNat + i.arg.toNat < limit
    all_goals by_cases ht : (i.store 2#256).toNat + i.arg.toNat < limit
    all_goals dsimp only [loc] at hb
    all_goals simp [hb, ht]
  · rw [Paths.withdraw_paths]
    simp only [Paths.withdraw, Paths.beforeCall, Paths.checked, Paths.slot,
      Paths.locked, Paths.mask, Tree.interpret, Message.interpret, eval_readStore, applyWrites,
      W.eval, Op.apply, masked, List.map_cons, List.map_nil, specification, fits, adjust, request,
      key, asset]
    simp only [r3, r2, r0, read_other i.store 3#256 1#256 2#256 (by decide),
      read_other _ 2#256 _ 0#256 (by decide), read_other i.store 3#256 1#256 0#256 (by decide),
      underflow]
    simp only [enough, BitVec.ofNat_eq_ofNat]
    cases hr : token (request .withdraw i) <;> simp only [request, asset, BitVec.ofNat_eq_ofNat] at hr <;>
      simp only [hr, reduceCtorEq, and_false, if_false, and_true]
    all_goals by_cases hv : i.value = 0#256 <;> simp only [hv, true_and, false_and, if_true, if_false]
    all_goals by_cases hg : i.store 3#256 = 0#256 <;> simp only [hg, true_and, false_and, if_true, if_false]
    all_goals try rw [unlock _ _ _ _ h3 (by assumption)]
    all_goals by_cases hb : i.arg.toNat ≤ (i.store loc).toNat
    all_goals by_cases ht : i.arg.toNat ≤ (i.store 2#256).toNat
    all_goals dsimp only [loc] at hb
    all_goals simp [hb, ht, sub_nat]
theorem bytecode_eq_spec (k : Method) (i : Inputs) (layout : Layout i.hash)
    (token : Call → Reply) : runMethod k i token = specification k i token :=
  bytecode_eq_spec_at k i (layout.apart _) token

end Bank
