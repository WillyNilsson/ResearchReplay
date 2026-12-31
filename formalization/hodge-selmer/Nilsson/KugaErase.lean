module

public import Nilsson.KugaTrace

/-! Generating the full endomorphism algebra with Clifford vectors,
right multiplications and the parity operator. The two coefficients in
a one-generator expansion are extracted inside that algebra. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

variable (R : Subalgebra K (End K (CliffordAlgebra Q)))
variable (hL : ∀ t, left Q t ∈ R) (hR : ∀ y, mulRight K y ∈ R)
    (hI : (involute.toLinearMap : End K (CliffordAlgebra Q)) ∈ R)

def flipAt (t : T) : End K C :=
  (Q t)⁻¹ • (left Q t * mulRight K (ι Q t) * involute.toLinearMap)

def constantAt (t : T) : End K C := (2 : K)⁻¹ • ((1 : End K C) + flipAt Q t)

def linearAt (t : T) : End K C :=
  (Q t)⁻¹ • (left Q t * (1 - constantAt Q t))

include hL hR hI in
omit [CharZero K] in
theorem constant_mem (t : T) : constantAt Q t ∈ R :=
  R.smul_mem (R.add_mem R.one_mem
    (R.smul_mem (R.mul_mem (R.mul_mem (hL t) (hR _)) hI) _)) _

include hL hR hI in
omit [CharZero K] in
theorem linear_mem (t : T) : linearAt Q t ∈ R :=
  R.smul_mem (R.mul_mem (hL t) (R.sub_mem R.one_mem (constant_mem Q R hL hR hI t))) _

omit [CharZero K] in
theorem flip_apply (t : T) (x : C) :
    flipAt Q t x = (Q t)⁻¹ • (ι Q t * (involute x * ι Q t)) := rfl

omit [CharZero K] in
theorem flip_expand {t : T} (ht : Q t ≠ 0) {a b : C}
    (ha : involute a * ι Q t = ι Q t * a) (hb : involute b * ι Q t = ι Q t * b) :
    flipAt Q t (a + ι Q t * b) = a - ι Q t * b := by
  have inv (x : C) : (Q t)⁻¹ • (ι Q t * (ι Q t * x)) = x := by
    rw [← mul_assoc,ι_sq_scalar,← Algebra.smul_def,inv_smul_smul₀ ht]
  rw [flip_apply,map_add,map_mul,involute_ι,add_mul,ha,neg_mul,neg_mul,mul_assoc,hb,
    mul_add,mul_neg,smul_add,smul_neg,inv,inv,sub_eq_add_neg]

theorem coeffs {t : T} (ht : Q t ≠ 0) {a b : C}
    (ha : involute a * ι Q t = ι Q t * a) (hb : involute b * ι Q t = ι Q t * b) :
    constantAt Q t (a + ι Q t * b) = a ∧ linearAt Q t (a + ι Q t * b) = b := by
  have he : constantAt Q t (a + ι Q t * b) = a := by
    rw [constantAt,LinearMap.smul_apply,LinearMap.add_apply,flip_expand Q ht ha hb]
    change (2:K)⁻¹ • ((a + ι Q t * b) + (a - ι Q t * b)) = a
    rw [add_add_sub_cancel,← two_smul K,inv_smul_smul₀ two_ne_zero]
  refine ⟨he,?_⟩
  rw [linearAt,LinearMap.smul_apply,mul_apply_eq_comp,LinearMap.sub_apply,he,left_apply]
  change (Q t)⁻¹ • (ι Q t * ((a + ι Q t * b) - a)) = b
  rw [add_sub_cancel_left,← mul_assoc,ι_sq_scalar,← Algebra.smul_def,inv_smul_smul₀ ht]

end Nilsson.Kuga
