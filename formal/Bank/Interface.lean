import Bank.Dispatch

namespace Bank

private def viewResult (i : Inputs) (v : Word) : Outcome :=
  if i.value = 0 then .ok i.store [] 32 [v] else .revert

/-- Complete public ABI. Calldata may have trailing bytes. All public methods
are nonpayable. The address getter also requires a clean ABI address word. -/
def interfaceSpec (i : Inputs) (policy : Call → Reply) : Outcome :=
  let sel := i.firstWord >>> 224
  let size := i.dataLength.toNat
  if size < 4 then .revert
  else if sel = 0x27e235e3 then
    if 36 ≤ size ∧ i.arg = (i.arg.truncate 160).zeroExtend 256 then
      viewResult i (i.store (key i (i.arg.truncate 160))) else .revert
  else if sel = 0x2e1a7d4d then
    if 36 ≤ size then specification .withdraw i policy else .revert
  else if sel = 0x7d882097 then viewResult i (i.store 2)
  else if sel = 0xb6b55f25 then
    if 36 ≤ size then specification .deposit i policy else .revert
  else if sel = 0xfc0c546a then viewResult i ((asset i.store).zeroExtend 256)
  else .revert

private theorem flag_zero (b : Bool) : flag b = 0 ↔ b = false := by cases b <;> decide
private theorem lengthCheck (l n : Word) (h4 : 4 ≤ l.toNat) (bound : l.toNat < 2^64) (small : n.toNat ≤ 32) :
    flag ((-4 + l).slt n) = 0 ↔ 4+n.toNat ≤ l.toNat := by
  have hn : n.toInt = (n.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  have le : (4 : Word) ≤ l := h4
  have sub : (-4 + l).toNat = l.toNat - 4 := by
    rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le le]
    rfl
  have hl : (-4 + l).toInt = ((-4 + l).toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  rw [flag_zero, BitVec.slt_eq_decide, decide_eq_false_iff_not, hl, hn, sub]
  omega

private theorem mask_cast (a : Word) : a &&& BitVec.ofNat 256 (2^160-1) = (a.truncate 160).zeroExtend 256 := by
  change a &&& (BitVec.allOnes 160).setWidth (96+160) = _
  rw [BitVec.and_setWidth_allOnes 96 160 a]
  exact (BitVec.setWidth_eq_append (x := a.setWidth 160) (w := 256) (by decide)).symm
private theorem difference_zero (x y : Word) : x-y = 0 ↔ x=y := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [← BitVec.toNat_inj]
  change (x-y).toNat = 0 ↔ x.toNat = y.toNat
  rw [BitVec.toNat_sub]
  omega

private theorem select_eval (i : Inputs) (p : Call → Reply) (n : W) (yes no : Tree) :
    (Dispatch.select n yes no).interpret i p =
      if i.firstWord >>> 224 = n.eval i then yes.interpret i p else no.interpret i p := by
  simp only [Dispatch.select, Tree.interpret, W.eval, Op.apply, flag_zero, beq_eq_false_iff_ne]
  by_cases h : i.firstWord >>> 224 = n.eval i
  · simp [h]
  · simp [h, Ne.symm h]

private theorem sized_eval (i : Inputs) (p : Call → Reply) (h4 : 4 ≤ i.dataLength.toNat)
    (bound : i.dataLength.toNat < 2^64) (n : Word) (small : n.toNat ≤ 32) (path : Tree)
    (shape : ∃ body, path = .branch .value body .revert) :
    (Dispatch.sized (.num n) path).interpret i p =
      if 4+n.toNat ≤ i.dataLength.toNat then path.interpret i p else .revert := by
  obtain ⟨body,rfl⟩ := shape
  simp only [Dispatch.sized, Tree.interpret, W.eval, Op.apply, lengthCheck _ _ h4 bound small]
  by_cases v : i.value = 0 <;> simp only [v, if_true, if_false, ite_self]

private theorem has_selector (l : Word) :
    flag (flag (decide (l < 4#256)) == 0#256) = 0 ↔ l.toNat < 4 := by
  by_cases h : l < 4#256
  · simp [h, flag, show l.toNat < 4 from h]
  · simp [h, flag, show ¬ l.toNat < 4 from h]

/-- Every calldata byte string of length below 2^64, including unknown
selectors and malformed arguments, has the specified runtime outcome. -/
theorem runtime_eq_interface_at (i : Inputs) (apart : Apart i.hash i.caller) (policy : Call → Reply)
    (bound : i.dataLength.toNat < 2^64) :
    (execute runtime (rawABI runtime)).interpret i policy = interfaceSpec i policy := by
  rw [Dispatch.all_paths]
  unfold Dispatch.dispatcher interfaceSpec
  simp only [Tree.interpret, W.eval, Op.apply]
  by_cases short : i.dataLength.toNat < 4
  · erw [if_pos ((has_selector _).mpr short), if_pos short]
  have h4 : 4 ≤ i.dataLength.toNat := Nat.le_of_not_lt short
  erw [if_neg (mt (has_selector _).mp short), if_neg short]
  simp only [select_eval]
  have size32 := sized_eval i policy h4 bound 32 (by decide)
  have size0 := sized_eval i policy h4 bound 0 (by decide)
  erw [size32 Dispatch.balance ⟨_,rfl⟩, size32 Paths.withdraw ⟨_,rfl⟩,
    size0 (Paths.getter (.load 2)) ⟨_,rfl⟩, size32 Paths.deposit ⟨_,rfl⟩,
    size0 (Paths.getter (.bin .band (.load 0) Paths.mask)) ⟨_,rfl⟩]
  have wd := bytecode_eq_spec_at .withdraw i apart policy
  have dp := bytecode_eq_spec_at .deposit i apart policy
  rw [runMethod, Method.selector, Paths.withdraw_paths] at wd
  rw [runMethod, Method.selector, Paths.deposit_paths] at dp
  rw [wd, dp]
  simp only [show 4+(0 : Word).toNat = 4 from rfl, show 4+(32 : Word).toNat = 36 from rfl, h4,
    if_true, Dispatch.balance, Paths.getter, Tree.interpret, W.eval, Op.apply, Paths.mask, mask_cast,
    difference_zero, List.map_nil, List.map_cons, applyWrites, asset, key, viewResult]
  by_cases large : 36 ≤ i.dataLength.toNat <;>
    by_cases clean : i.arg = (i.arg.truncate 160).zeroExtend 256 <;>
    by_cases payable : i.value = 0 <;> simp only [large, payable, if_true, if_false, true_and, false_and, ite_self] <;>
    first | rw [if_pos clean, if_pos clean] | rw [if_neg clean, if_neg clean] | rfl
  all_goals rfl

theorem runtime_eq_interface (i : Inputs) (layout : Layout i.hash) (policy : Call → Reply)
    (bound : i.dataLength.toNat < 2^64) :
    (execute runtime (rawABI runtime)).interpret i policy = interfaceSpec i policy :=
  runtime_eq_interface_at i (layout.apart _) policy bound

/-- CALLDATALOAD reads 32 big-endian bytes, padding the suffix with zeroes. -/
def calldataWord (data : ByteArray) (offset : Nat) : Word :=
  (List.range 32).foldl (fun w j =>
    (w <<< 8) ||| BitVec.ofNat 256 (data[offset+j]?.getD 0).toNat) 0

def withCalldata (i : Inputs) (data : ByteArray) : Inputs :=
  {i with dataLength := BitVec.ofNat 256 data.size,
          firstWord := calldataWord data 0, arg := calldataWord data 4}

theorem calldata_refines_at (i : Inputs) (apart : Apart i.hash i.caller) (policy : Call → Reply)
    (data : ByteArray) (bound : data.size < 2^64) :
    (execute runtime (rawABI runtime)).interpret (withCalldata i data) policy =
      interfaceSpec (withCalldata i data) policy := by
  apply runtime_eq_interface_at (withCalldata i data) apart
  simp only [withCalldata, BitVec.toNat_ofNat]
  omega

theorem calldata_refines (i : Inputs) (layout : Layout i.hash) (policy : Call → Reply)
    (data : ByteArray) (bound : data.size < 2^64) :
    (execute runtime (rawABI runtime)).interpret (withCalldata i data) policy =
      interfaceSpec (withCalldata i data) policy :=
  calldata_refines_at i (layout.apart _) policy data bound

end Bank
