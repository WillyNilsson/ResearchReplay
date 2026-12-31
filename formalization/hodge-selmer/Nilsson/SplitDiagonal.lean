module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring

/-! Orthogonal coordinates and determinant control for symmetric matrices. -/

@[expose] public section
noncomputable section
namespace Nilsson.Split
open Module Matrix LinearMap
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

theorem orthogonal (odd : (2 : k) ≠ 0) (A : Matrix ι ι k) (sym : A.IsSymm)
    (n : ℕ) (size : Fintype.card ι = n) :
    ∃ (b : Basis (Fin n) k (ι → k)) (w : Fin n → k),
      A.toBilin'.toMatrix b = diagonal w := by
  let := invertibleOfNonzero odd
  have hd : finrank k (ι → k) = n := by simp [size]
  have h := BilinForm.exists_orthogonal_basis (BilinForm.isSymm_iff.mp
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr sym))
  rw [hd] at h
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun i => A.toBilin' (b i) (b i),?_⟩
  apply Matrix.ext
  intro i j
  rw [BilinForm.toMatrix_apply,diagonal_apply]
  split
  · subst j
    rfl
  next hij => exact hb hij

theorem determinant (A : Matrix ι ι k) (nz : A.det ≠ 0) (sq : IsSquare A.det)
    (n : ℕ) (size : Fintype.card ι = n) (b : Basis (Fin n) k (ι → k)) :
    (A.toBilin'.toMatrix b).det ≠ 0 ∧ IsSquare (A.toBilin'.toMatrix b).det := by
  let e := Fintype.equivFinOfCardEq size
  let b₀ := (Pi.basisFun k ι).reindex e
  have he : A.toBilin'.toMatrix b₀ = reindex e e A := by
    apply Matrix.ext
    intro i j
    simp [b₀]
  have hb : (b₀.toMatrix b).det ≠ 0 := by
    rw [← Basis.det_apply]
    exact (b₀.isUnit_det b).ne_zero
  rw [← BilinForm.toMatrix_mul_basis_toMatrix b₀ b,he,det_mul,det_mul,det_transpose,
    det_reindex_self]
  refine ⟨mul_ne_zero (mul_ne_zero hb nz) hb,?_⟩
  obtain ⟨u,hu⟩ := sq
  refine ⟨(b₀.toMatrix b).det * u,?_⟩
  rw [hu]
  ring

end Nilsson.Split
end
