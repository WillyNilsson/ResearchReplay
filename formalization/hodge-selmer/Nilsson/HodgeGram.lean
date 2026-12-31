module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Basic.Real.Star
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Real scalar extension of the primitive pairing

The precise base change is the bilinear form on ℝ ⊗[ℚ] M. Rational
orthogonalization makes the strict sign visible after extension, including
the case of a zero-dimensional quotient.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

open LinearMap (BilinForm BilinMap)
open Module Finset
open scoped TensorProduct

variable {M I : Type*} [AddCommGroup M] [Module ℚ M]

/-- A finite-dimensional rational form with the strict sign on both scalar fields. -/
structure Positive (B : BilinForm ℚ M) : Prop where
  finite : FiniteDimensional ℚ M
  symmetric : B.IsSymm
  rational : (BilinMap.toQuadraticMap B).PosDef
  real : (BilinMap.toQuadraticMap (B.baseChange ℝ)).PosDef

theorem real_expansion [Fintype I] (B : BilinForm ℚ M) (e : Basis I ℚ M) (a : I → ℝ) :
    B.baseChange ℝ (∑ i, a i • e.baseChange ℝ i) (∑ i, a i • e.baseChange ℝ i) =
      ∑ i, a i * ∑ j, (B (e i) (e j) : ℝ) * a j := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Basis.baseChange_apply,
    BilinForm.baseChange_tmul, mul_one, Rat.smul_def, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Rational orthogonalization followed by scalar extension. -/
theorem positive_baseChange [FiniteDimensional ℚ M] (B : BilinForm ℚ M)
    (hs : B.IsSymm) (hp : ∀ x : M, x ≠ 0 → 0 < B x x) :
    ∀ x : ℝ ⊗[ℚ] M, x ≠ 0 → 0 < B.baseChange ℝ x x := by
  obtain ⟨e, he⟩ := BilinForm.exists_orthogonal_basis (BilinForm.isSymm_iff.mp hs)
  intro x hx
  let a := fun i => (e.baseChange ℝ).repr x i
  have hex : ∑ i, a i • e.baseChange ℝ i = x := (e.baseChange ℝ).sum_repr _
  have hn : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact hx (by rw [← hex]; simp [h])
  have hd (i) : (∑ j, (B (e i) (e j) : ℝ) * a j) = (B (e i) (e i) : ℝ) * a i := by
    apply Finset.sum_eq_single_of_mem i (mem_univ i)
    intro j _ hj
    rw [show B (e i) (e j) = 0 from he hj.symm, Rat.cast_zero, zero_mul]
  have hpos (i) : 0 < (B (e i) (e i) : ℝ) := Rat.cast_pos.mpr (hp _ (e.ne_zero i))
  have hsquare (i) : a i * ((B (e i) (e i) : ℝ) * a i) = (B (e i) (e i) : ℝ) * a i ^ 2 := by ring
  rw [← hex, real_expansion B e a]
  simp_rw [hd, hsquare]
  obtain ⟨j,hj⟩ := hn
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))
    ⟨j, mem_univ j, mul_pos (hpos j) (sq_pos_of_ne_zero hj)⟩

theorem Positive.of_rational [FiniteDimensional ℚ M] {B : BilinForm ℚ M}
    (hs : B.IsSymm) (hp : ∀ x : M, x ≠ 0 → 0 < B x x) : Positive B :=
  ⟨inferInstance, hs, hp, positive_baseChange B hs hp⟩

/-- The Gram matrix in any rational basis stays positive definite over the reals. -/
theorem Positive.gram [Fintype I] {B : BilinForm ℚ M} (h : Positive B) (e : Basis I ℚ M) :
    (Matrix.of fun i j => (B (e i) (e j) : ℝ)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [Matrix.of_apply, Matrix.of_apply, star_trivial, h.symmetric.eq]
  intro a ha
  have hn : (∑ i, a i • e.baseChange ℝ i) ≠ 0 :=
    fun hz => ha (funext ((Fintype.linearIndependent_iff.mp
      (e.baseChange ℝ).linearIndependent) a hz))
  have hp : 0 < B.baseChange ℝ (∑ i, a i • e.baseChange ℝ i) (∑ i, a i • e.baseChange ℝ i) :=
    h.real _ hn
  rw [real_expansion] at hp
  rw [star_trivial]
  exact hp

end Nilsson.Hodge

#print axioms Nilsson.Hodge.positive_baseChange
#print axioms Nilsson.Hodge.Positive.gram
