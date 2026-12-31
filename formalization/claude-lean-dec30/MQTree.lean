-- Scope note: this file formalizes the finite combinatorial and arithmetic core of
-- Lemma `tree`. It does not formalize the whole lemma.
--  (1) Nesting of balls (finite model): for a fixed centre x, with c distributed by a
--      finitely supported mass μ, the mass of {c : μ(B(x, d(x,c))) ≤ v} is at most v.
--      Distances to x are an arbitrary real function f on a finite set S.
--  (2) Two-branch comparison for the tree of nested balls, in discretized form.
--      Height intervals have lengths ℓ_k ≥ 0, and the two disjoint branches have
--      masses a_k, b_k ≥ 0. Then
--        L(u(x,·)-u(y,·)) = Σ ℓ_k √(a_k+b_k)
--                         ≤ W(x,y) = Σ ℓ_k √a_k + Σ ℓ_k √b_k
--                         ≤ √2 · L(u(x,·)-u(y,·)).
--  (3) Assembly of the constants. Suppose the two-branch comparison holds and the
--      error estimate is perturbative of size E, with E = log 6 + 2 in the paper. Then
--        D ≤ W + 2E   and   W ≤ √2 D + 2√2 E.
-- Isolated hypotheses, not formalized here: the chain bound d/6 ≤ R, the identification
-- of L_μ on the finite level sets with the discretized sums, and the tail estimate
-- giving E. These enter (3) only as explicit real-number hypotheses. The conclusion
-- itself is never assumed.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MQTree

/-- Nesting of balls: the μ-mass of the set of points whose ball around the centre
(radius = their own distance f c) has mass ≤ v, is at most v. -/
theorem mass_sublevel_le {ι : Type*} (S : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ c ∈ S, 0 ≤ μ c) (f : ι → ℝ) (v : ℝ) (hv : 0 ≤ v) :
    ∑ c ∈ S.filter (fun c => ∑ c' ∈ S.filter (fun c' => f c' ≤ f c), μ c' ≤ v), μ c
      ≤ v := by
  rcases Finset.eq_empty_or_nonempty
      (S.filter (fun c => ∑ c' ∈ S.filter (fun c' => f c' ≤ f c), μ c' ≤ v)) with h | h
  · rw [h, Finset.sum_empty]; exact hv
  · obtain ⟨c0, hc0, hmax⟩ := Finset.exists_max_image _ f h
    have hc0' := Finset.mem_filter.mp hc0
    have hsub : S.filter (fun c => ∑ c' ∈ S.filter (fun c' => f c' ≤ f c), μ c' ≤ v)
        ⊆ S.filter (fun c' => f c' ≤ f c0) := by
      intro c hc
      rw [Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hc).1, hmax c hc⟩
    calc ∑ c ∈ S.filter (fun c => ∑ c' ∈ S.filter (fun c' => f c' ≤ f c), μ c' ≤ v), μ c
        ≤ ∑ c ∈ S.filter (fun c' => f c' ≤ f c0), μ c := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i hi _
          exact hμ i (Finset.mem_filter.mp hi).1
      _ ≤ v := hc0'.2

lemma sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 : 0 ≤ Real.sqrt a * Real.sqrt b :=
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have h4 : 0 ≤ Real.sqrt a + Real.sqrt b :=
    add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq h4

lemma add_sqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 * Real.sqrt (a + b) := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h4 : 0 ≤ Real.sqrt a + Real.sqrt b :=
    add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc Real.sqrt a + Real.sqrt b = Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) :=
        (Real.sqrt_sq h4).symm
    _ ≤ Real.sqrt (2 * (a + b)) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)])

/-- Two-branch comparison: L ≤ W ≤ √2 L, in discretized layer-cake form. -/
theorem branch_bounds {ι : Type*} (K : Finset ι) (ℓ a b : ι → ℝ)
    (hℓ : ∀ k ∈ K, 0 ≤ ℓ k) (ha : ∀ k ∈ K, 0 ≤ a k) (hb : ∀ k ∈ K, 0 ≤ b k) :
    (∑ k ∈ K, ℓ k * Real.sqrt (a k + b k))
        ≤ (∑ k ∈ K, ℓ k * Real.sqrt (a k)) + ∑ k ∈ K, ℓ k * Real.sqrt (b k) ∧
    (∑ k ∈ K, ℓ k * Real.sqrt (a k)) + ∑ k ∈ K, ℓ k * Real.sqrt (b k)
        ≤ Real.sqrt 2 * ∑ k ∈ K, ℓ k * Real.sqrt (a k + b k) := by
  have hsplit : (∑ k ∈ K, ℓ k * Real.sqrt (a k)) + (∑ k ∈ K, ℓ k * Real.sqrt (b k))
      = ∑ k ∈ K, ℓ k * (Real.sqrt (a k) + Real.sqrt (b k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (sqrt_add_le _ _ (ha k hk) (hb k hk)) (hℓ k hk)
  · rw [hsplit, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    calc ℓ k * (Real.sqrt (a k) + Real.sqrt (b k))
        ≤ ℓ k * (Real.sqrt 2 * Real.sqrt (a k + b k)) :=
          mul_le_mul_of_nonneg_left (add_sqrt_le _ _ (ha k hk) (hb k hk)) (hℓ k hk)
      _ = Real.sqrt 2 * (ℓ k * Real.sqrt (a k + b k)) := by ring

/-- Assembly of constants: from Lu ≤ W ≤ √2 Lu and |D - Lu| ≤ 2E
(the error estimate, isolated as a hypothesis), D ≤ W + 2E and W ≤ √2 D + 2√2 E. -/
theorem tree_metric_bounds (D Lu W E : ℝ) (hE : 0 ≤ E)
    (h1 : Lu ≤ W) (h2 : W ≤ Real.sqrt 2 * Lu)
    (hD1 : D ≤ Lu + 2 * E) (hD2 : Lu ≤ D + 2 * E) :
    D ≤ W + 2 * E ∧ W ≤ Real.sqrt 2 * D + 2 * Real.sqrt 2 * E := by
  refine ⟨by linarith, ?_⟩
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have := mul_le_mul_of_nonneg_left hD2 hs
  nlinarith

end MQTree

-- Nesting of balls in the finite model.
#print axioms MQTree.mass_sublevel_le
-- Two-branch comparison L ≤ W ≤ √2 L.
#print axioms MQTree.branch_bounds
-- Assembly of the constants in the tree bound (error estimate as hypothesis).
#print axioms MQTree.tree_metric_bounds
