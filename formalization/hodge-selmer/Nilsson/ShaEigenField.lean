module

public import Nilsson.ShaEigenRow
import Mathlib.Tactic.Ring

/-! The eigenline test over arbitrary extension fields. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil
open Matrix Algebra Module Finset
open scoped Classical

variable {k B C Ω : Type*} [Field k] [Field B] [Field C] [Field Ω]
    [Algebra k B] [Algebra k C] [Algebra k Ω]
    {ι : Type*} [Fintype ι] (b : Basis ι k B)

theorem scalar_row (j : C →ₐ[k] Ω) (T : Matrix ι ι k) (v : ι → C) (i : ι) :
    j ((T.map (algebraMap k C) *ᵥ v) i) = (T.map (algebraMap k Ω) *ᵥ (j ∘ v)) i := by
  simp only [mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,j.commutes,Function.comp_apply]

theorem scalar_coord (j : C →ₐ[k] Ω) (f : B →ₐ[k] C) (z : ι → C) :
    j (coord b f z) = coord b (j.comp f) (j ∘ z) := by
  simp only [coord,map_sum,map_mul,AlgHom.comp_apply,Function.comp_apply]

variable [FiniteDimensional k B] [Algebra.IsSeparable k B]
  (p : PowerBasis k B) (f : B →ₐ[k] C) (z : Fin p.dim → C)
  (eig : (leftMulMatrix p.basis p.gen).map (algebraMap k C) *ᵥ z = f p.gen • z)

include eig

theorem row_embedded (β : B) (i : Fin p.dim) :
    ((twisted p.basis β).map (algebraMap k C) *ᵥ z) i =
      f β * f (p.basis i) * coord p.basis f z := by
  let j := IsScalarTower.toAlgHom k C (AlgebraicClosure C)
  have he : (leftMulMatrix p.basis p.gen).map (algebraMap k (AlgebraicClosure C)) *ᵥ (j ∘ z) =
      (j.comp f) p.gen • (j ∘ z) := by
    ext t
    rw [← scalar_row j,eig,Pi.smul_apply,smul_eq_mul,map_mul]
    rfl
  apply (show Function.Injective j from j.injective)
  rw [scalar_row j,map_mul,map_mul,scalar_coord]
  exact row_eigen p (j.comp f) _ he _ _

theorem coord_ne (ne : z ≠ 0) : coord p.basis f z ≠ 0 := by
  intro hc
  have he : (twisted p.basis 1).map (algebraMap k C) *ᵥ z = 0 := by
    ext i
    rw [row_embedded p f z eig,hc,mul_zero,Pi.zero_apply]
  have hd := (Matrix.exists_mulVec_eq_zero_iff).mp ⟨z,ne,he⟩
  have hh : (twisted p.basis 1).det ≠ 0 := by
    rw [twisted_det,map_one,mul_one]
    exact discr_not_zero_of_basis _ _
  apply hh
  apply (algebraMap k C).injective
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hd,map_zero]

theorem evaluate (β : B) :
    z ⬝ᵥ ((twisted p.basis β).map (algebraMap k C) *ᵥ z) = f β * (coord p.basis f z) ^ 2 := by
  rw [pow_two,← mul_assoc]
  conv_rhs => arg 2; unfold coord
  rw [dotProduct,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [row_embedded p f z eig]
  ring

theorem evaluate_first (α : B) :
    f (deriv p) * (z ⬝ᵥ ((first p α).map (algebraMap k C) *ᵥ z)) =
      f α * (coord p.basis f z) ^ 2 := by
  have hd : deriv p ≠ 0 := (Algebra.IsSeparable.isSeparable k p.gen).aeval_derivative_ne_zero
    (minpoly.aeval k p.gen)
  rw [first,evaluate p f z eig,← mul_assoc,← map_mul,mul_div_cancel₀ _ hd]

theorem square_eigen (α : B) (ne : z ≠ 0) :
    IsSquare (f α) ↔
      IsSquare (f (deriv p) * (z ⬝ᵥ ((first p α).map (algebraMap k C) *ᵥ z))) := by
  rw [evaluate_first p f z eig]
  constructor
  · intro h
    exact h.mul ⟨_,pow_two _⟩
  rintro ⟨w,hw⟩
  refine ⟨w / coord p.basis f z,?_⟩
  rw [← pow_two,div_pow,pow_two w,← hw,mul_div_cancel_right₀ _ (pow_ne_zero _ (coord_ne p f z eig ne))]

end Nilsson.ShaBase.Pencil
end
