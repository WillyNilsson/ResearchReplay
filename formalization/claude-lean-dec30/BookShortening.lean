import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BookShortening

Algebraic core of the shortening lemma (Lemma `shorten`).

The geometric inputs are NOT derived here. They are isolated as explicit hypotheses:
* `0 ≤ B v0 v0`. In the paper this comes from Lemma `contact` on `H_x`, or from
  `v0` being supported on a triple.
* The symmetrized cross terms `B v0 (u i) + B (u i) v0` are at least `c`. In the paper
  this holds near a contact by continuity, since at `v = z, t = 0` they equal `c_j`.
* The matrix entries `B (u i) (u j)` are at least `-C`.
* The weights `x i` are nonnegative. In the paper they are the coordinates `v_j` on `S_z`.
* `C * (∑ x i) ≤ c`. In the paper this is arranged by shrinking the neighborhood.

The compactness step is formalized abstractly: local positivity on open
neighborhoods, each for small `t`, gives a uniform small `t` on a compact set.
-/

namespace BookShortening

open Finset

theorem sum_left {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s : Finset ι) (x : ι → ℝ) (u : ι → V) (c : V) :
    B (∑ i ∈ s, x i • u i) c = ∑ i ∈ s, x i * B (u i) c := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, ih]

theorem sum_right {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s : Finset ι) (x : ι → ℝ) (u : ι → V) (c : V) :
    B c (∑ i ∈ s, x i • u i) = ∑ i ∈ s, x i * B c (u i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, map_smul, smul_eq_mul, ih]

/-- Expansion of the quadratic value of `v0 + ∑ x_i u_i` under a bilinear form. -/
theorem expand {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s : Finset ι) (x : ι → ℝ) (u : ι → V) (v0 : V) :
    B (v0 + ∑ i ∈ s, x i • u i) (v0 + ∑ i ∈ s, x i • u i)
      = B v0 v0 + ∑ i ∈ s, x i * (B v0 (u i) + B (u i) v0)
        + ∑ i ∈ s, x i * ∑ j ∈ s, x j * B (u i) (u j) := by
  simp only [map_add, LinearMap.add_apply]
  rw [sum_right B s x u v0, sum_left B s x u v0, sum_left B s x u]
  simp only [sum_right]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- Scope: contact-neighborhood estimate (the displayed inequality in Lemma `shorten`).
All geometric inputs are explicit hypotheses. Conclusion:
`B[v] ≥ B[v0] + c·T - C·T² ≥ 0` with `T = ∑ x_i`, and also `c·T - C·T² ≥ 0`. -/
theorem contact_estimate {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s : Finset ι) (x : ι → ℝ) (u : ι → V) (v0 : V)
    (c C : ℝ) (_hc : 0 < c)
    (hQ : 0 ≤ B v0 v0)
    (hcross : ∀ i ∈ s, c ≤ B v0 (u i) + B (u i) v0)
    (hmat : ∀ i ∈ s, ∀ j ∈ s, -C ≤ B (u i) (u j))
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hsmall : C * (∑ i ∈ s, x i) ≤ c) :
    B v0 v0 + c * (∑ i ∈ s, x i) - C * (∑ i ∈ s, x i) ^ 2
        ≤ B (v0 + ∑ i ∈ s, x i • u i) (v0 + ∑ i ∈ s, x i • u i)
      ∧ 0 ≤ c * (∑ i ∈ s, x i) - C * (∑ i ∈ s, x i) ^ 2
      ∧ 0 ≤ B (v0 + ∑ i ∈ s, x i • u i) (v0 + ∑ i ∈ s, x i • u i) := by
  have h1 : c * (∑ i ∈ s, x i) ≤ ∑ i ∈ s, x i * (B v0 (u i) + B (u i) v0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hcross i hi) (hx i hi)
  have h2 : -C * (∑ i ∈ s, x i) ^ 2 ≤ ∑ i ∈ s, x i * ∑ j ∈ s, x j * B (u i) (u j) := by
    have e : -C * (∑ i ∈ s, x i) ^ 2 = ∑ i ∈ s, x i * ∑ j ∈ s, x j * (-C) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    rw [e]
    apply Finset.sum_le_sum
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (hx i hi)
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hmat i hi j hj) (hx j hj)
  have hT : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hx
  have h3 : 0 ≤ c * (∑ i ∈ s, x i) - C * (∑ i ∈ s, x i) ^ 2 := by
    have e : c * (∑ i ∈ s, x i) - C * (∑ i ∈ s, x i) ^ 2
        = (∑ i ∈ s, x i) * (c - C * (∑ i ∈ s, x i)) := by ring
    rw [e]
    exact mul_nonneg hT (sub_nonneg.2 hsmall)
  have hlow : B v0 v0 + c * (∑ i ∈ s, x i) - C * (∑ i ∈ s, x i) ^ 2
      ≤ B (v0 + ∑ i ∈ s, x i • u i) (v0 + ∑ i ∈ s, x i • u i) := by
    rw [expand]
    linarith
  exact ⟨hlow, h3, by linarith⟩

/-- Scope: uniform small perturbation principle via a finite subcover.
Suppose each point of a compact set `K` has an open neighborhood `U` and a `δ > 0` such that
`P t v` holds for all `0 < t < δ` and all `v ∈ U ∩ K`. Then a single `δ > 0` works on all of `K`.
In the paper `K` is the unit section of the kernel cone and `P t v` means `B_t[v] ≥ 0`. -/
theorem uniform_small {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (P : ℝ → X → Prop)
    (hloc : ∀ z ∈ K, ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
      ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ∀ v ∈ U, v ∈ K → P t v) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ∀ v ∈ K, P t v := by
  classical
  choose U hUo hzU δ hδ hP using hloc
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun i : K => U i.1 i.2)
    (fun i => hUo i.1 i.2) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzU z hz⟩)
  have key : ∀ s : Finset K, ∃ d > 0, ∀ i ∈ s, d ≤ δ i.1 i.2 := by
    intro s
    refine Finset.induction_on s ⟨1, one_pos, by simp⟩ ?_
    intro a t _ha ih
    obtain ⟨d, hd, hds⟩ := ih
    refine ⟨min d (δ a.1 a.2), lt_min hd (hδ a.1 a.2), ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hds i hi)
  obtain ⟨d, hd, hds⟩ := key s
  refine ⟨d, hd, fun t ht0 htd v hv => ?_⟩
  have hmem := hs hv
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨i, hi, hvi⟩ := hmem
  exact hP i.1 i.2 t ht0 (lt_of_lt_of_le htd (hds i hi)) v hvi hv

end BookShortening

#print axioms BookShortening.contact_estimate
#print axioms BookShortening.uniform_small
