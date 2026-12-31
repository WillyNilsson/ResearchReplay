import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# RankContraction

This file is an algebraic model of Sections 3 and 5 of the excerpt.

* Multiindices are `a : (i : I) → Fin (p i + 1)`.
* `h i k` is the test response of factor `i` in degree `k`, for example
  `∫ Θ_i [c(E_i)^{-1}]_k`.
* `C a` is the mixed residual coefficient.

The geometric inputs are isolated as hypotheses:
* algebraicity of the mixed classes,
* contraction into single-factor algebraic subspaces (Section 3),
* annihilation (1) of the single-factor algebraic subspace by `Θ_i`,
* the support identity of Section 4.
-/

namespace RankContraction

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Paired top-coefficient identity: only the top multiindex survives. -/
theorem top_coeff {K : Type*} [Field K] (p : I → ℕ) (h : (i : I) → ℕ → K)
    (hvan : ∀ i k, 0 < k → k < p i → h i k = 0)
    (C : ((i : I) → Fin (p i + 1)) → K)
    (hC0 : ∀ a, (∃ i, (a i : ℕ) = 0) → C a = 0)
    (hCtop : C (fun i => Fin.last (p i)) = 1) :
    ∑ a, C a * ∏ i, h i (a i) = ∏ i, h i (p i) := by
  rw [Finset.sum_eq_single (fun i => Fin.last (p i))]
  · simp [hCtop]
  · intro a _ ha
    by_cases hz : ∃ i, (a i : ℕ) = 0
    · rw [hC0 a hz, zero_mul]
    · push_neg at hz
      have hex : ∃ i, a i ≠ Fin.last (p i) := by
        by_contra hc
        push_neg at hc
        exact ha (funext hc)
      obtain ⟨i, hi⟩ := hex
      have hlt : (a i : ℕ) < p i := by
        have h1 := (a i).is_lt
        have h2 : (a i : ℕ) ≠ p i := fun e => hi (Fin.ext (by rw [Fin.val_last]; exact e))
        omega
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (hvan i _ (Nat.pos_of_ne_zero (hz i)) hlt), mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- The top product is nonzero. -/
theorem top_ne_zero {K : Type*} [Field K] (p : I → ℕ) (h : (i : I) → ℕ → K)
    (htop : ∀ i, h i (p i) ≠ 0) :
    ∏ i, h i (p i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => htop i)

/-- Excess bound: if `s < ∑ p` forces the paired sum to vanish, then `s ≥ ∑ p`. -/
theorem excess_bound {K : Type*} [Field K] (p : I → ℕ) (h : (i : I) → ℕ → K)
    (hvan : ∀ i k, 0 < k → k < p i → h i k = 0)
    (htop : ∀ i, h i (p i) ≠ 0)
    (C : ((i : I) → Fin (p i + 1)) → K)
    (hC0 : ∀ a, (∃ i, (a i : ℕ) = 0) → C a = 0)
    (hCtop : C (fun i => Fin.last (p i)) = 1)
    (s : ℕ) (hsupp : s < ∑ i, p i → ∑ a, C a * ∏ i, h i (a i) = 0) :
    ∑ i, p i ≤ s := by
  by_contra hc
  push_neg at hc
  have h0 := hsupp hc
  rw [top_coeff p h hvan C hC0 hCtop] at h0
  exact top_ne_zero p h htop h0

/-- Mixed vanishing derived from contraction plus annihilation (Section 3 model).

* `α a` is a mixed algebraic class, lying in `Amix a`.
* For each zero coordinate `i`, the contraction `κ a i` sends `Amix a` into the
  single-factor algebraic subspace `Alg i`.
* `Θ i` annihilates `Alg i`; this is hypothesis (1).
* `C a` equals the pairing of `Θ i` with the contraction, for any zero coordinate `i`. -/
theorem mixed_vanishing {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (p : I → ℕ)
    (Alg : I → Submodule K V) (Θ : I → V →ₗ[K] K)
    (hann : ∀ i, ∀ v ∈ Alg i, Θ i v = 0)
    (Amix : ((i : I) → Fin (p i + 1)) → Submodule K W)
    (κ : ((i : I) → Fin (p i + 1)) → I → W →ₗ[K] V)
    (hmap : ∀ a i, (a i : ℕ) = 0 → ∀ w ∈ Amix a, κ a i w ∈ Alg i)
    (α : ((i : I) → Fin (p i + 1)) → W) (hα : ∀ a, α a ∈ Amix a)
    (C : ((i : I) → Fin (p i + 1)) → K)
    (hCeval : ∀ a i, (a i : ℕ) = 0 → C a = Θ i (κ a i (α a))) :
    ∀ a, (∃ i, (a i : ℕ) = 0) → C a = 0 := by
  rintro a ⟨i, hi⟩
  rw [hCeval a i hi]
  exact hann i _ (hmap a i hi _ (hα a))

/-- Scope: full algebraic chain from the contraction model to the excess bound.

The hypotheses are:
* contraction and annihilation, giving mixed vanishing;
* vanishing of lower positive responses and nonvanishing of top responses;
* normalization `C(top) = 1`;
* the support identity of Section 4, taken as a hypothesis.

The conclusions are:
* the paired top-coefficient identity;
* nonvanishing of the paired sum;
* the bound `s ≥ ∑ p`.

Positivity of `p i` is part of the setting but is not needed by the algebra. -/
theorem rank_contraction_main {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (p : I → ℕ) (_hp : ∀ i, 0 < p i)
    (h : (i : I) → ℕ → K)
    (hvan : ∀ i k, 0 < k → k < p i → h i k = 0)
    (htop : ∀ i, h i (p i) ≠ 0)
    (Alg : I → Submodule K V) (Θ : I → V →ₗ[K] K)
    (hann : ∀ i, ∀ v ∈ Alg i, Θ i v = 0)
    (Amix : ((i : I) → Fin (p i + 1)) → Submodule K W)
    (κ : ((i : I) → Fin (p i + 1)) → I → W →ₗ[K] V)
    (hmap : ∀ a i, (a i : ℕ) = 0 → ∀ w ∈ Amix a, κ a i w ∈ Alg i)
    (α : ((i : I) → Fin (p i + 1)) → W) (hα : ∀ a, α a ∈ Amix a)
    (C : ((i : I) → Fin (p i + 1)) → K)
    (hCeval : ∀ a i, (a i : ℕ) = 0 → C a = Θ i (κ a i (α a)))
    (hCtop : C (fun i => Fin.last (p i)) = 1)
    (s : ℕ) (hsupp : s < ∑ i, p i → ∑ a, C a * ∏ i, h i (a i) = 0) :
    (∑ a, C a * ∏ i, h i (a i) = ∏ i, h i (p i)) ∧
    (∑ a, C a * ∏ i, h i (a i) ≠ 0) ∧ ∑ i, p i ≤ s := by
  have hC0 := mixed_vanishing p Alg Θ hann Amix κ hmap α hα C hCeval
  have hid := top_coeff p h hvan C hC0 hCtop
  refine ⟨hid, ?_, excess_bound p h hvan htop C hC0 hCtop s hsupp⟩
  rw [hid]
  exact top_ne_zero p h htop

end RankContraction

#print axioms RankContraction.top_coeff
#print axioms RankContraction.excess_bound
#print axioms RankContraction.mixed_vanishing
#print axioms RankContraction.rank_contraction_main
