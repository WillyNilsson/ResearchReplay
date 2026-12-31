module

public import Nilsson.ShaEigenPoly
public import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! A simple eigenline of a self-adjoint operator is nonisotropic. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil
open Matrix Polynomial Module

variable {κ ι : Type*} [Field κ] [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι κ) (t : κ)
    (simple : T.charpoly.derivative.eval t ≠ 0)
    (z : ι → κ) (hz : z ≠ 0) (eig : T *ᵥ z = t • z)

include simple hz eig

theorem line (w : ι → κ) (hw : T *ᵥ w = t • w) :
    ∃ c : κ, c • z = w := by
  have hd : finrank κ (Module.End.eigenspace T.mulVecLin t) ≤ 1 := by
    refine (LinearMap.finrank_eigenspace_le _ _).trans ?_
    rw [Matrix.charpoly_mulVecLin]
    exact le_of_not_gt (fun h => simple
      ((one_lt_rootMultiplicity_iff_isRoot (Matrix.charpoly_monic T).ne_zero).mp h).2)
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hd
  obtain ⟨a,ha⟩ := hv ⟨z,Module.End.mem_eigenspace_iff.mpr eig⟩
  obtain ⟨b,hb⟩ := hv ⟨w,Module.End.mem_eigenspace_iff.mpr hw⟩
  have he : a • v.val = z := congrArg Subtype.val ha
  have hn : a ≠ 0 := by
    rintro rfl
    exact hz (he.symm.trans (zero_smul _ _))
  refine ⟨b/a,?_⟩
  rw [← he,smul_smul,div_mul_cancel₀ _ hn]
  exact congrArg Subtype.val hb

theorem nonisotropic (ht : T.charpoly.IsRoot t) (G : Matrix ι ι κ)
    (hG : Tᵀ * G = G * T) (inv : G.det ≠ 0) : z ⬝ᵥ (G *ᵥ z) ≠ 0 := by
  intro iso
  obtain ⟨q,hq,h⟩ := projection T t ht
  have hqz := poly_act T t z eig q
  rw [hq] at hqz
  apply inv
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,hz,dotProduct_eq_zero _ (fun y => ?_)⟩
  obtain ⟨c,hc⟩ := line T t simple z hz eig _ (h y)
  apply mul_left_cancel₀ simple
  rw [mul_zero,dotProduct_comm,← smul_eq_mul,← dotProduct_smul,
    ← mulVec_smul,← hqz,mulVec_mulVec,← poly_adjoint T _ hG,
    ← mulVec_mulVec,dotProduct_transpose_mulVec,← hc,dotProduct_smul,
    dotProduct_comm,iso,smul_zero]

end Nilsson.ShaBase.Pencil
end
