module

public import Nilsson.RealDeterminant

/-!
# Clearing one inverse by alternating the cut legs

Insert the rank-one tensor u ⊗ w in turn at every position and
normalize by b!. This symmetric presentation is the derivative
formula of Proposition clearing. It uses no inverse in the operation
that produces the cleared tensor.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealDet

open Equiv Finset Matrix

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

def insertion (M : Matrix I I K) (u w : I → K) : Double I K :=
  fun a b => ∑ j, w (b j) * ∏ i, if i=j then u (a i) else M (a i) (b i)

def cleared (M : Matrix I I K) (u w : I → K) : Double I K :=
  fun a b => ((Nat.factorial (Fintype.card I) : K))⁻¹ * alternate (insertion M u w) a b

omit [CharZero K] in
theorem insert_columns (M : Matrix I I K) (u w : I → K) (b : Word I) :
    alt (fun a => insertion M u w a b) id =
    ∑ j, w (b j) * ((M.submatrix id b).updateCol j u).det := by
  simp only [alt, insertion, Function.id_comp, mul_sum, Matrix.det_apply',
    Matrix.updateCol_apply, submatrix_apply, id_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro σ _
  rw [mul_left_comm]
  rfl

omit [CharZero K] in
theorem insert_permutation (M : Matrix I I K) (h : IsUnit M.det) (u w : I → K) (σ : Perm I) :
    alt (fun a => insertion M u w a σ) id =
      (w ⬝ᵥ (M⁻¹ *ᵥ u)) * (M.submatrix id σ).det := by
  let v := M⁻¹ *ᵥ u
  have he : M *ᵥ v = u := by rw [show v = M⁻¹ *ᵥ u from rfl, mulVec_mulVec, mul_nonsing_inv M h,
    one_mulVec]
  have hv : (fun k => ∑ i, v (σ i) • (M.submatrix id σ) k i) = u := by
    funext k
    simp only [submatrix_apply, id_eq, smul_eq_mul]
    rw [Equiv.sum_comp σ (fun j => v j * M k j)]
    exact (dotProduct_comm v (M k)).trans (congrFun he k)
  have hc (j : I) : ((M.submatrix id σ).updateCol j u).det =
      v (σ j) * (M.submatrix id σ).det := by
    have H := Matrix.det_updateCol_sum (M.submatrix id σ) j (v ∘ σ)
    rw [show (fun k => ∑ i, (v ∘ σ) i • (M.submatrix id σ) k i) = u from hv] at H
    exact H
  rw [insert_columns]
  simp_rw [hc, ← mul_assoc]
  rw [← sum_mul, Equiv.sum_comp σ (fun j => w j * v j)]
  rfl

omit [CharZero K] in
theorem inserted_identity (M : Matrix I I K) (h : IsUnit M.det) (u w : I → K) :
    alternate (insertion M u w) id id =
      (w ⬝ᵥ (M⁻¹ *ᵥ u)) * alternate (copies M) id id := by
  simp only [alternate]
  simp only [alt, Function.id_comp]
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  change ε K σ * alt (fun a => insertion M u w a σ) id = _ * (ε K σ * alt (fun a => copies M a σ) id)
  rw [insert_permutation M h, row_alt, mul_left_comm]

/-- The two free vector slots have been replaced by an ordinary
polynomial tensor operation. The result is the required contraction
tensored with the determinant tensor. -/
theorem cleared_eq (M : Matrix I I K) (h : IsUnit M.det) (u w : I → K) (a b : Word I) :
    cleared M u w a b = (w ⬝ᵥ (M⁻¹ *ᵥ u)) * determinantTensor M a b := by
  rw [cleared, determinantTensor, alternate_factor, alternate_factor (copies M) a b,
    inserted_identity M h]
  ring

/-- Single basis components make this operation available under
arbitrary contractions and sums. -/
theorem cleared_single (M : Matrix I I K) (h : IsUnit M.det) (i j : I) (a b : Word I) :
    cleared M (Pi.single i 1) (Pi.single j 1) a b = M⁻¹ j i * determinantTensor M a b := by
  rw [cleared_eq M h, single_dotProduct, mulVec_single]
  simp

end Nilsson.RealDet

#print axioms Nilsson.RealDet.cleared_eq
#print axioms Nilsson.RealDet.cleared_single
