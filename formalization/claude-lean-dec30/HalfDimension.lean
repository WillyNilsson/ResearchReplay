import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# HalfDimension

Abstract linear-algebra form of the dimension comparison (3):
`2 a ≤ a + a' ≤ h + d`.

* `V` is the lower ambient (Hodge) space, with `h = dim V`.
* `A ≤ V` is the lower cycle space, with `a = dim A`.
* `W` is the upper ambient space and `B ≤ W` is the upper cycle space,
  with `a' = dim B`.
* `J : W ≃ V` is a (semi)linear equivalence identifying the upper ambient
  space with the lower one. It plays the role of `J_m`.
* `d = dim (A ⊓ J B)`.

The geometric input (hard Lefschetz) is isolated as a hypothesis. It is an
injective linear map `f : V → W` carrying `A` into `B`.
-/

namespace HalfDimension

universe u

open Module

variable {K : Type*} [Field K] {V W : Type u}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A semilinear equivalence (with respect to a ring automorphism `σ` of `K`)
preserves the dimension of subspaces. -/
theorem finrank_map_semilinearEquiv {σ σ' : K →+* K}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (J : W ≃ₛₗ[σ] V) (B : Submodule K W) :
    finrank K (B.map (J : W →ₛₗ[σ] V)) = finrank K B := by
  have hbij : Function.Bijective (σ : K → K) := by
    constructor
    · intro x y hxy
      have h1 : σ' (σ x) = σ' (σ y) := by rw [hxy]
      rw [RingHomInvPair.comp_apply_eq, RingHomInvPair.comp_apply_eq] at h1
      exact h1
    · intro x
      exact ⟨σ' x, RingHomInvPair.comp_apply_eq₂⟩
  have hr : Module.rank K B = Module.rank K (B.map (J : W →ₛₗ[σ] V)) :=
    rank_eq_of_equiv_equiv (σ : K → K) (J.submoduleMap B).toAddEquiv hbij
      (by intro r m; exact (J.submoduleMap B).map_smulₛₗ r m)
  exact congrArg Cardinal.toNat hr.symm

/-- Right inequality of (3), semilinear version:
`a + a' ≤ h + d`, where `d = dim (A ⊓ J B)`. -/
theorem dim_comparison_semilinear {σ σ' : K →+* K}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] [FiniteDimensional K V]
    (J : W ≃ₛₗ[σ] V) (A : Submodule K V) (B : Submodule K W) :
    finrank K A + finrank K B ≤
      finrank K V + finrank K ↥(A ⊓ B.map (J : W →ₛₗ[σ] V)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A (B.map (J : W →ₛₗ[σ] V))
  have h2 := Submodule.finrank_le (A ⊔ B.map (J : W →ₛₗ[σ] V))
  have h3 := finrank_map_semilinearEquiv J B
  omega

/-- Right inequality of (3), ordinary linear version. -/
theorem dim_comparison_linear [FiniteDimensional K V]
    (J : W ≃ₗ[K] V) (A : Submodule K V) (B : Submodule K W) :
    finrank K A + finrank K B ≤
      finrank K V + finrank K ↥(A ⊓ B.map (J : W →ₗ[K] V)) :=
  dim_comparison_semilinear J A B

/-- Lower cycle dimension ≤ upper cycle dimension. This is obtained from an
injective linear map carrying the lower cycle space into the upper one. The
geometric input (hard Lefschetz) is the hypothesis on `f`. -/
theorem lower_le_upper [FiniteDimensional K W] (f : V →ₗ[K] W)
    (hf : Function.Injective f) (A : Submodule K V) (B : Submodule K W)
    (hAB : ∀ x ∈ A, f x ∈ B) :
    finrank K A ≤ finrank K B := by
  rw [(Submodule.equivMapOfInjective f hf A).finrank_eq]
  have hle : A.map f ≤ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hAB x hx
  exact Submodule.finrank_mono hle

/-- Full comparison (3), semilinear version: `2a ≤ a + a' ≤ h + d`. -/
theorem dim_comparison_full_semilinear {σ σ' : K →+* K}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (J : W ≃ₛₗ[σ] V) (f : V →ₗ[K] W) (hf : Function.Injective f)
    (A : Submodule K V) (B : Submodule K W) (hAB : ∀ x ∈ A, f x ∈ B) :
    2 * finrank K A ≤ finrank K A + finrank K B ∧
      finrank K A + finrank K B ≤
        finrank K V + finrank K ↥(A ⊓ B.map (J : W →ₛₗ[σ] V)) := by
  have h1 := lower_le_upper f hf A B hAB
  have h2 := dim_comparison_semilinear J A B
  constructor
  · omega
  · exact h2

/-- Full comparison (3), ordinary linear version. -/
theorem dim_comparison_full_linear
    [FiniteDimensional K V] [FiniteDimensional K W]
    (J : W ≃ₗ[K] V) (f : V →ₗ[K] W) (hf : Function.Injective f)
    (A : Submodule K V) (B : Submodule K W) (hAB : ∀ x ∈ A, f x ∈ B) :
    2 * finrank K A ≤ finrank K A + finrank K B ∧
      finrank K A + finrank K B ≤
        finrank K V + finrank K ↥(A ⊓ B.map (J : W →ₗ[K] V)) :=
  dim_comparison_full_semilinear J f hf A B hAB

/-- Majority consequence. If `2a > h`, then
`d ≥ 2a - h > 0`, so `A ⊓ J B` is nontrivial. -/
theorem majority_intersection {σ σ' : K →+* K}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (J : W ≃ₛₗ[σ] V) (f : V →ₗ[K] W) (hf : Function.Injective f)
    (A : Submodule K V) (B : Submodule K W) (hAB : ∀ x ∈ A, f x ∈ B)
    (hmaj : finrank K V < 2 * finrank K A) :
    2 * finrank K A - finrank K V ≤
        finrank K ↥(A ⊓ B.map (J : W →ₛₗ[σ] V)) ∧
      A ⊓ B.map (J : W →ₛₗ[σ] V) ≠ ⊥ := by
  obtain ⟨h1, h2⟩ := dim_comparison_full_semilinear J f hf A B hAB
  refine ⟨by omega, ?_⟩
  intro hbot
  have h0 : finrank K ↥(A ⊓ B.map (J : W →ₛₗ[σ] V)) = 0 := by
    rw [hbot]
    simp
  omega

/-- Paired-sum version over a finset of degrees.

`c` is a complementary involution on `s` (for example `r ↦ 2mn - r`). The
hypothesis `hpair` is the middle inequality of (3) at each degree. At a fixed
point (the middle degree), it is the single inequality `2a ≤ h + d`. The
conclusion is `2 ∑ a ≤ ∑ h + ∑ d`. -/
theorem paired_sum {ι : Type*} (s : Finset ι) (c : ι → ι)
    (hc : ∀ i ∈ s, c i ∈ s) (hinv : ∀ i ∈ s, c (c i) = i)
    (a h d : ι → ℕ) (hpair : ∀ i ∈ s, a i + a (c i) ≤ h i + d i) :
    2 * ∑ i ∈ s, a i ≤ ∑ i ∈ s, h i + ∑ i ∈ s, d i := by
  have hre : ∑ i ∈ s, a (c i) = ∑ i ∈ s, a i :=
    Finset.sum_nbij' c c hc hc hinv hinv (fun i _ => rfl)
  calc 2 * ∑ i ∈ s, a i = ∑ i ∈ s, (a i + a (c i)) := by
        rw [Finset.sum_add_distrib, hre]
        omega
    _ ≤ ∑ i ∈ s, (h i + d i) := Finset.sum_le_sum hpair
    _ = ∑ i ∈ s, h i + ∑ i ∈ s, d i := Finset.sum_add_distrib

end HalfDimension

-- Scope: semilinear right inequality of (3)
#print axioms HalfDimension.dim_comparison_semilinear
-- Scope: linear right inequality of (3)
#print axioms HalfDimension.dim_comparison_linear
-- Scope: lower ≤ upper from an injective map
#print axioms HalfDimension.lower_le_upper
-- Scope: full (3), semilinear and linear
#print axioms HalfDimension.dim_comparison_full_semilinear
#print axioms HalfDimension.dim_comparison_full_linear
-- Scope: majority gives a nontrivial intersection of guaranteed size
#print axioms HalfDimension.majority_intersection
-- Scope: finset paired-sum version with complementary involution
#print axioms HalfDimension.paired_sum
