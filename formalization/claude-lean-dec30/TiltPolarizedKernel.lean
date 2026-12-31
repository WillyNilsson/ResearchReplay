import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kernel of a sum of adjoint-squares (cf. Section 3, "Positivity and the exact power formula")

Setting: a real inner product space `E`, finitely many linear operators `T i`, and
abstract adjoints `R i` with `⟪T i x, y⟫ = ⟪x, R i y⟫` for all `x y`.
Put `A = ∑ i, R i ∘ T i`. We prove:
* `⟪A x, x⟫ = ∑ i, ⟪T i x, T i x⟫` (positivity is derived, not assumed);
* `ker A = ⨅ i, ker (T i)` (the joint kernel), with no finite-dimensionality;
* in finite dimension, `finrank (range A) + finrank (⨅ i, ker (T i)) = finrank E`;
* if the joint kernel is trivial, `A` is a linear equivalence.
-/

namespace TiltPolarizedKernel

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The sum of adjoint-squares `∑ i, R i ∘ T i`. -/
noncomputable def sumAdjSq (T R : ι → E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  ∑ i, (R i) ∘ₗ (T i)

lemma sumAdjSq_apply (T R : ι → E →ₗ[ℝ] E) (x : E) :
    sumAdjSq T R x = ∑ i, R i (T i x) := by
  simp [sumAdjSq, LinearMap.sum_apply]

/-- The quadratic form of `A` is a sum of squares (derived positivity). -/
theorem inner_sumAdjSq_self (T R : ι → E →ₗ[ℝ] E)
    (hadj : ∀ i x y, ⟪T i x, y⟫ = ⟪x, R i y⟫) (x : E) :
    ⟪sumAdjSq T R x, x⟫ = ∑ i, ⟪T i x, T i x⟫ := by
  rw [sumAdjSq_apply, sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hadj i x (T i x)]
  exact (real_inner_comm _ _).symm

/-- Exact joint-kernel statement: `ker (∑ R i ∘ T i) = ⋂ ker (T i)`. -/
theorem ker_sumAdjSq (T R : ι → E →ₗ[ℝ] E)
    (hadj : ∀ i x y, ⟪T i x, y⟫ = ⟪x, R i y⟫) :
    LinearMap.ker (sumAdjSq T R) = ⨅ i, LinearMap.ker (T i) := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_iInf]
  simp only [LinearMap.mem_ker]
  constructor
  · intro hA i
    have h : ∑ j, ⟪T j x, T j x⟫ = 0 := by
      rw [← inner_sumAdjSq_self T R hadj x, hA, inner_zero_left]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => real_inner_self_nonneg (x := T j x))).1 h i (Finset.mem_univ i)
    exact inner_self_eq_zero.1 hi
  · intro h
    rw [sumAdjSq_apply]
    simp [h]

/-- Rank formula in finite dimension. -/
theorem finrank_range_sumAdjSq [FiniteDimensional ℝ E] (T R : ι → E →ₗ[ℝ] E)
    (hadj : ∀ i x y, ⟪T i x, y⟫ = ⟪x, R i y⟫) :
    Module.finrank ℝ (LinearMap.range (sumAdjSq T R))
        + Module.finrank ℝ (⨅ i, LinearMap.ker (T i) : Submodule ℝ E)
      = Module.finrank ℝ E := by
  rw [← ker_sumAdjSq T R hadj]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- Rank formula, subtraction form. -/
theorem finrank_range_sumAdjSq' [FiniteDimensional ℝ E] (T R : ι → E →ₗ[ℝ] E)
    (hadj : ∀ i x y, ⟪T i x, y⟫ = ⟪x, R i y⟫) :
    Module.finrank ℝ (LinearMap.range (sumAdjSq T R))
      = Module.finrank ℝ E
          - Module.finrank ℝ (⨅ i, LinearMap.ker (T i) : Submodule ℝ E) := by
  have := finrank_range_sumAdjSq T R hadj
  omega

/-- Trivial joint kernel ⇒ `A` is a linear equivalence (finite dimension). -/
theorem exists_linearEquiv_sumAdjSq [FiniteDimensional ℝ E] (T R : ι → E →ₗ[ℝ] E)
    (hadj : ∀ i x y, ⟪T i x, y⟫ = ⟪x, R i y⟫)
    (hK : (⨅ i, LinearMap.ker (T i) : Submodule ℝ E) = ⊥) :
    ∃ e : E ≃ₗ[ℝ] E, (e : E →ₗ[ℝ] E) = sumAdjSq T R := by
  have hker : LinearMap.ker (sumAdjSq T R) = ⊥ := by
    rw [ker_sumAdjSq T R hadj, hK]
  have hinj : Function.Injective (sumAdjSq T R) := LinearMap.ker_eq_bot.1 hker
  have hsurj : Function.Surjective (sumAdjSq T R) :=
    LinearMap.injective_iff_surjective.1 hinj
  refine ⟨LinearEquiv.ofBijective (sumAdjSq T R) ⟨hinj, hsurj⟩, ?_⟩
  ext x
  first
    | exact LinearEquiv.ofBijective_apply _ _
    | exact LinearEquiv.ofBijective_apply _
    | exact LinearEquiv.ofBijective_apply (sumAdjSq T R) x
    | rfl

end TiltPolarizedKernel

#print axioms TiltPolarizedKernel.inner_sumAdjSq_self
#print axioms TiltPolarizedKernel.ker_sumAdjSq
#print axioms TiltPolarizedKernel.finrank_range_sumAdjSq
#print axioms TiltPolarizedKernel.finrank_range_sumAdjSq'
#print axioms TiltPolarizedKernel.exists_linearEquiv_sumAdjSq
