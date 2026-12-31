import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ForestMixed

open Finset

/-- `log x ≤ x - 1` for `x > 0`, derived from `x + 1 ≤ exp x`. -/
lemma log_le_sub_one' {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

/-- `log x ≤ x / 2` for `x > 0`, via `log x = log (x/2) + log 2 ≤ (x/2 - 1) + 1`. -/
lemma log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := log_le_sub_one' (half_pos hx)
  have h2 : Real.log 2 ≤ 2 - 1 := log_le_sub_one' (by norm_num)
  have h3 : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [← Real.log_mul (half_pos hx).ne' two_ne_zero]
    congr 1
    ring
  linarith

/-- The elementary inequality `a b |log (a/b)| ≤ (a² + b²)/2` for `a, b > 0`. -/
lemma mul_abs_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b * |Real.log (a / b)| ≤ (a ^ 2 + b ^ 2) / 2 := by
  have hab : 0 < a / b := div_pos ha hb
  have hba : 0 < b / a := div_pos hb ha
  have h1 := log_le_half hab
  have h2 := log_le_half hba
  have h3 : Real.log (b / a) = - Real.log (a / b) := by
    rw [← Real.log_inv, inv_div]
  have hp : 0 < a * b := mul_pos ha hb
  rcases abs_cases (Real.log (a / b)) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    have hm : a * b * Real.log (a / b) ≤ a * b * (a / b / 2) :=
      mul_le_mul_of_nonneg_left h1 hp.le
    have hc : a / b * b = a := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hb.ne', mul_one]
    have e : a * b * (a / b / 2) = a ^ 2 / 2 := by
      calc a * b * (a / b / 2) = a * (a / b * b) / 2 := by ring
        _ = a ^ 2 / 2 := by rw [hc]; ring
    nlinarith [sq_nonneg b]
  · rw [h]
    have hm : a * b * Real.log (b / a) ≤ a * b * (b / a / 2) :=
      mul_le_mul_of_nonneg_left h2 hp.le
    have hc : b / a * a = b := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self ha.ne', mul_one]
    have e : a * b * (b / a / 2) = b ^ 2 / 2 := by
      calc a * b * (b / a / 2) = b * (b / a * a) / 2 := by ring
        _ = b ^ 2 / 2 := by rw [hc]; ring
    rw [h3] at hm
    nlinarith [sq_nonneg a]

/-- Scope: the mixed-edge estimate.  For finite index sets `I, J`, an adjacency
predicate `E`, degree bounds `≤ d` on both sides, nonnegative vectors `f, z`
with `∑ f² ≤ 1`, `∑ z² ≤ 1`, and edge probabilities `P i j` bounded by
`|log (f i / z j)| / d` whenever both endpoints are positive, the total
`∑_{edges} P i j f i z j` is at most `1`.  Zero endpoints need no log bound. -/
theorem mixed_edge_bound {I J : Type*} [Fintype I] [Fintype J]
    (E : I → J → Prop) [∀ i j, Decidable (E i j)] (d : ℝ) (hd : 0 < d)
    (hdegI : ∀ i, ((Finset.univ.filter (fun j => E i j)).card : ℝ) ≤ d)
    (hdegJ : ∀ j, ((Finset.univ.filter (fun i => E i j)).card : ℝ) ≤ d)
    (f : I → ℝ) (z : J → ℝ) (hf : ∀ i, 0 ≤ f i) (hz : ∀ j, 0 ≤ z j)
    (hf2 : ∑ i, f i ^ 2 ≤ 1) (hz2 : ∑ j, z j ^ 2 ≤ 1)
    (P : I → J → ℝ) (hP0 : ∀ i j, 0 ≤ P i j)
    (hP : ∀ i j, E i j → 0 < f i → 0 < z j → P i j ≤ |Real.log (f i / z j)| / d) :
    ∑ i, ∑ j, (if E i j then P i j * f i * z j else 0) ≤ 1 := by
  have h2d : 0 < 2 * d := by linarith
  have hdi : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have key : ∀ i j, (if E i j then P i j * f i * z j else 0) ≤
      (if E i j then f i ^ 2 / (2 * d) else 0) +
      (if E i j then z j ^ 2 / (2 * d) else 0) := by
    intro i j
    by_cases h : E i j
    · rw [if_pos h, if_pos h, if_pos h]
      rcases (hf i).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, zero_mul]
        have q1 := div_nonneg (sq_nonneg (0:ℝ)) h2d.le
        have q2 := div_nonneg (sq_nonneg (z j)) h2d.le
        linarith
      rcases (hz j).eq_or_lt with h0' | h0'
      · rw [← h0', mul_zero]
        have q1 := div_nonneg (sq_nonneg (f i)) h2d.le
        have q2 := div_nonneg (sq_nonneg (0:ℝ)) h2d.le
        linarith
      have hfz : 0 ≤ f i * z j := (mul_pos h0 h0').le
      have hk := mul_abs_log_le h0 h0'
      calc P i j * f i * z j = P i j * (f i * z j) := by ring
        _ ≤ |Real.log (f i / z j)| / d * (f i * z j) :=
            mul_le_mul_of_nonneg_right (hP i j h h0 h0') hfz
        _ = f i * z j * |Real.log (f i / z j)| * d⁻¹ := by ring
        _ ≤ (f i ^ 2 + z j ^ 2) / 2 * d⁻¹ := mul_le_mul_of_nonneg_right hk hdi
        _ = f i ^ 2 / (2 * d) + z j ^ 2 / (2 * d) := by ring
    · simp [h]
  have hrow : ∀ i, ∑ j, (if E i j then f i ^ 2 / (2 * d) else 0) ≤ f i ^ 2 / 2 := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ f i ^ 2 / (2 * d) := div_nonneg (sq_nonneg _) h2d.le
    refine le_trans (mul_le_mul_of_nonneg_right (hdegI i) hnn) ?_
    apply le_of_eq
    calc d * (f i ^ 2 / (2 * d)) = (d * f i ^ 2) / (d * 2) := by ring
      _ = f i ^ 2 / 2 := mul_div_mul_left _ _ hd.ne'
  have hcol : ∀ j, ∑ i, (if E i j then z j ^ 2 / (2 * d) else 0) ≤ z j ^ 2 / 2 := by
    intro j
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ z j ^ 2 / (2 * d) := div_nonneg (sq_nonneg _) h2d.le
    refine le_trans (mul_le_mul_of_nonneg_right (hdegJ j) hnn) ?_
    apply le_of_eq
    calc d * (z j ^ 2 / (2 * d)) = (d * z j ^ 2) / (d * 2) := by ring
      _ = z j ^ 2 / 2 := mul_div_mul_left _ _ hd.ne'
  have hfh : ∑ i, f i ^ 2 / 2 + ∑ i, f i ^ 2 / 2 = ∑ i, f i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hzh : ∑ j, z j ^ 2 / 2 + ∑ j, z j ^ 2 / 2 = ∑ j, z j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hA : ∑ i, ∑ j, (if E i j then f i ^ 2 / (2 * d) else 0) ≤ 1 / 2 := by
    calc ∑ i, ∑ j, (if E i j then f i ^ 2 / (2 * d) else 0)
        ≤ ∑ i, f i ^ 2 / 2 := Finset.sum_le_sum (fun i _ => hrow i)
      _ ≤ 1 / 2 := by linarith
  have hB : ∑ i, ∑ j, (if E i j then z j ^ 2 / (2 * d) else 0) ≤ 1 / 2 := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, (if E i j then z j ^ 2 / (2 * d) else 0)
        ≤ ∑ j, z j ^ 2 / 2 := Finset.sum_le_sum (fun j _ => hcol j)
      _ ≤ 1 / 2 := by linarith
  calc ∑ i, ∑ j, (if E i j then P i j * f i * z j else 0)
      ≤ ∑ i, ∑ j, ((if E i j then f i ^ 2 / (2 * d) else 0) +
          (if E i j then z j ^ 2 / (2 * d) else 0)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => key i j))
    _ = ∑ i, ∑ j, (if E i j then f i ^ 2 / (2 * d) else 0) +
          ∑ i, ∑ j, (if E i j then z j ^ 2 / (2 * d) else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hA hB
    _ = 1 := by norm_num

end ForestMixed

-- Scope: elementary inequality a*b*|log(a/b)| ≤ (a²+b²)/2 for a,b > 0.
#print axioms ForestMixed.mul_abs_log_le
-- Scope: the mixed-edge estimate ∑_{edges} P_ij f_i z_j ≤ 1.
#print axioms ForestMixed.mixed_edge_bound
