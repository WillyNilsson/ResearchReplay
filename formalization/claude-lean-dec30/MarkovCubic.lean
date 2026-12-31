-- Module MarkovCubic: numeric aggregation from the quantitative appendix
-- (separation.tex, lines 1040-1078).
--
-- Scope: this file formalizes only the final finite-sum aggregation step,
-- with an explicit constant. The analytic inputs are not derived here:
-- reflection positivity, Jensen's inequality, the flag bound and the
-- posterior bound are taken as hypotheses on finitely many scales.
-- At each scale i < h these hypotheses say that T i ≥ 0 and T i ^ 2 ≤ B i,
-- and that the per-scale lower bound and the product bound hold.
-- The two local inequalities quoted in the source are proved separately as
-- genuine lemmas: f^2/max(ρ,f) ≥ f - ρ/4, and the exceptional-site bound
-- 4 V f ≤ C (U^2 + V^2) when f ≤ U + 4V.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MarkovCubic

open Finset

/-- Local input used for the lower bound on the averaged test:
for `ρ > 0` and `f ≥ 0`, `f^2 / max ρ f ≥ f - ρ/4`. -/
theorem sq_div_max_ge (ρ f : ℝ) (hρ : 0 < ρ) (hf : 0 ≤ f) :
    f - ρ / 4 ≤ f ^ 2 / max ρ f := by
  rcases le_total ρ f with h | h
  · rw [max_eq_right h, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hρ.le hf]
  · rw [max_eq_left h, le_div_iff₀ hρ]
    nlinarith [sq_nonneg (f - ρ / 2)]

/-- Local input for exceptional witnesses, with explicit constant:
if `V ≥ 0` and `f ≤ U + 4V`, then `4 V f ≤ 2 U^2 + 18 V^2`. -/
theorem exceptional_bound (U V f : ℝ) (hV : 0 ≤ V) (hf : f ≤ U + 4 * V) :
    4 * V * f ≤ 2 * U ^ 2 + 18 * V ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_left hf (by linarith : (0:ℝ) ≤ 4 * V),
    sq_nonneg (U - V)]

/-- Per-scale step: from `T ≥ 0`, the lower bound `T ≥ 3ρ/8 - U/2 - δ`
and `δ ∈ [0,1]`, we get `T^2 ≥ 9ρ^2/128 - 2(U^2+V^2+H+δ)`. -/
theorem pointwise_sq (ρ T U V H δ : ℝ) (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hH : 0 ≤ H) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlow : 3 * ρ / 8 - U / 2 - δ ≤ T) :
    9 * ρ ^ 2 / 128 - 2 * (U ^ 2 + V ^ 2 + H + δ) ≤ T ^ 2 := by
  have hx2 : (U / 2 + δ) ^ 2 ≤ U ^ 2 / 2 + 2 * δ := by
    have hdd : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0
    nlinarith [sq_nonneg (U / 2 - δ)]
  have hV2 := sq_nonneg V
  rcases le_total 0 (3 * ρ / 8 - U / 2 - δ) with hy | hy
  · have hTT : (3 * ρ / 8 - U / 2 - δ) * (3 * ρ / 8 - U / 2 - δ) ≤ T * T :=
      mul_le_mul hlow hlow hy hT
    nlinarith [sq_nonneg (3 * ρ / 8 - 2 * (U / 2 + δ))]
  · have ha : 0 ≤ 3 * ρ / 8 := by linarith
    have hax : 3 * ρ / 8 ≤ U / 2 + δ := by linarith
    have hsq : (3 * ρ / 8) * (3 * ρ / 8) ≤ (U / 2 + δ) * (U / 2 + δ) :=
      mul_le_mul hax hax ha (by linarith)
    nlinarith [sq_nonneg T, sq_nonneg ρ]

/-- Principal theorem (aggregation over `h` scales, explicit constant).
Hypotheses: `0 < ρ ≤ 1` and `C' ≥ 0`. For each `i < h`, `T i ≥ 0`,
`T i ^ 2 ≤ B i` (positivity and Jensen), `H i ≥ 0`, `δ i ∈ [0,1]`,
`T i ≥ 3ρ/8 - U i/2 - δ i`, and `ρ B i ≤ C' (U i^2 + V i^2 + H i)`.
The total error satisfies `Σ (U^2 + V^2 + H + δ) ≤ C`.
Conclusion: `h ρ^3 ≤ 128 (C C' + 2C) / 9`. -/
theorem cubic_aggregation (h : ℕ) (ρ C C' : ℝ) (T B U V H δ : ℕ → ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hC' : 0 ≤ C')
    (hT : ∀ i ∈ range h, 0 ≤ T i)
    (hB : ∀ i ∈ range h, T i ^ 2 ≤ B i)
    (hH : ∀ i ∈ range h, 0 ≤ H i)
    (hδ0 : ∀ i ∈ range h, 0 ≤ δ i)
    (hδ1 : ∀ i ∈ range h, δ i ≤ 1)
    (hsum : ∑ i ∈ range h, (U i ^ 2 + V i ^ 2 + H i + δ i) ≤ C)
    (hlow : ∀ i ∈ range h, 3 * ρ / 8 - U i / 2 - δ i ≤ T i)
    (hrel : ∀ i ∈ range h, ρ * B i ≤ C' * (U i ^ 2 + V i ^ 2 + H i)) :
    (h : ℝ) * ρ ^ 3 ≤ 128 * (C * C' + 2 * C) / 9 := by
  -- lower bound on Σ T^2
  have hp : ∀ i ∈ range h,
      9 * ρ ^ 2 / 128 - 2 * (U i ^ 2 + V i ^ 2 + H i + δ i) ≤ T i ^ 2 :=
    fun i hi => pointwise_sq ρ (T i) (U i) (V i) (H i) (δ i) hρ0 (hT i hi)
      (hH i hi) (hδ0 i hi) (hδ1 i hi) (hlow i hi)
  have hlowsum := Finset.sum_le_sum hp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Finset.mul_sum, nsmul_eq_mul] at hlowsum
  -- nonnegativity of the total error
  have hS0 : 0 ≤ ∑ i ∈ range h, (U i ^ 2 + V i ^ 2 + H i + δ i) := by
    apply Finset.sum_nonneg
    intro i hi
    nlinarith [sq_nonneg (U i), sq_nonneg (V i), hH i hi, hδ0 i hi]
  -- upper bound on ρ Σ T^2
  have hr : ∑ i ∈ range h, ρ * T i ^ 2
      ≤ ∑ i ∈ range h, C' * (U i ^ 2 + V i ^ 2 + H i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact le_trans (mul_le_mul_of_nonneg_left (hB i hi) hρ0.le) (hrel i hi)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hr
  have hq : ∑ i ∈ range h, (U i ^ 2 + V i ^ 2 + H i)
      ≤ ∑ i ∈ range h, (U i ^ 2 + V i ^ 2 + H i + δ i) := by
    apply Finset.sum_le_sum
    intro i hi
    linarith [hδ0 i hi]
  have hq2 : C' * ∑ i ∈ range h, (U i ^ 2 + V i ^ 2 + H i) ≤ C' * C :=
    mul_le_mul_of_nonneg_left (le_trans hq hsum) hC'
  have h1 := mul_le_mul_of_nonneg_left hlowsum hρ0.le
  have h2 := mul_le_mul_of_nonneg_right hρ1 hS0
  nlinarith

end MarkovCubic

-- Scope: local inequality f^2/max(ρ,f) ≥ f - ρ/4 for ρ > 0, f ≥ 0.
#print axioms MarkovCubic.sq_div_max_ge
-- Scope: exceptional bound 4 V f ≤ 2U^2 + 18V^2 when V ≥ 0, f ≤ U + 4V.
#print axioms MarkovCubic.exceptional_bound
-- Scope: end-to-end aggregation h ρ^3 ≤ 128 (C C' + 2C)/9 from the listed hypotheses.
#print axioms MarkovCubic.cubic_aggregation
