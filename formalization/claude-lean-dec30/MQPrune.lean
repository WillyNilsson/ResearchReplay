import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Finite entropy bounds for pruning. The specific tree law, choice of the
threshold and approximation by the replacement tree are separate steps. -/
namespace MQPrune
open Finset Real
variable {ι : Type*}

lemma tangent (x c : ℝ) (hx : 0 < x) (hc : 0 < c) :
    log x ≤ log c + x * c⁻¹ - 1 := by
  have t := log_le_sub_one_of_pos (div_pos hx hc)
  rw [log_div hx.ne' hc.ne', div_eq_mul_inv] at t
  linarith

/-- Finite conditional Jensen with an upper estimate for the mean.
No normalization or division by the mass of a fiber is needed. -/
theorem conditional (s : Finset ι) (p x : ι → ℝ) {c : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 < x i) (hc : 0 < c)
    (hm : ∑ i ∈ s, p i * x i ≤ (∑ i ∈ s, p i) * c) :
    ∑ i ∈ s, p i * log (x i) ≤ (∑ i ∈ s, p i) * log c := by
  have h := mul_le_mul_of_nonneg_right hm (inv_pos.mpr hc).le
  rw [mul_assoc (∑ i ∈ s, p i) c, mul_inv_cancel₀ hc.ne', mul_one] at h
  calc
    _ ≤ ∑ i ∈ s, (p i * log c + (p i * x i) * c⁻¹ - p i) := by
      apply sum_le_sum
      intro i hi
      have hh := mul_le_mul_of_nonneg_left (tangent _ c (hx i hi) hc) (hp i hi)
      convert hh using 1
      ring
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
      linarith

/-- The discarded set may have probability zero. -/
theorem pruning (s : Finset ι) (p r : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hm : ∑ i ∈ s, p i * r i ≤ 1) :
    ∑ i ∈ s, p i * log (1 + r i) ≤
      (∑ i ∈ s, p i) * log (1 + 1 / (∑ i ∈ s, p i)) := by
  have ha : 0 ≤ ∑ i ∈ s, p i := sum_nonneg hp
  rcases ha.eq_or_lt with hz | hz
  · have hzero : ∀ i ∈ s, p i = 0 := by
      intro i hi
      exact le_antisymm ((single_le_sum hp hi).trans hz.ge) (hp i hi)
    have hsum : ∑ i ∈ s, p i * log (1 + r i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [hzero i hi, zero_mul]
    rw [hsum, ← hz, zero_mul]
  · have hpos := div_pos (show (0:ℝ) < 1 from one_pos) hz
    refine conditional s p (fun i => 1 + r i) hp
      (fun i hi => add_pos_of_pos_of_nonneg one_pos (hr i hi)) (add_pos one_pos hpos) ?_
    simp only [mul_add, mul_one, sum_add_distrib]
    rw [one_div, mul_inv_cancel₀ hz.ne']
    exact add_le_add le_rfl hm

/-- Exact discarded contribution with the additional mixture weight λ.
The restricted moment bound follows from a bound on all paths by positivity. -/
theorem discarded (s : Finset ι) (p r : ι → ℝ) {L : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, 0 < r i) (hL : 0 < L)
    (hm : ∑ i ∈ s, p i * r i ≤ 1) :
    ∑ i ∈ s, p i * log (r i / L) ≤
      (∑ i ∈ s, p i) * log (1 / L) +
      (∑ i ∈ s, p i) * log (1 + 1 / (∑ i ∈ s, p i)) := by
  have h := pruning s p r hp (fun i hi => (hr i hi).le) hm
  calc
    _ ≤ ∑ i ∈ s, (p i * log (1 / L) + p i * log (1 + r i)) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_add, log_div (hr i hi).ne' hL.ne', log_div one_ne_zero hL.ne', log_one]
      apply mul_le_mul_of_nonneg_left _ (hp i hi)
      have hd := log_le_log (hr i hi) (show r i ≤ 1 + r i by linarith)
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      exact add_le_add le_rfl h
end MQPrune

#print axioms MQPrune.conditional
#print axioms MQPrune.pruning
#print axioms MQPrune.discarded
