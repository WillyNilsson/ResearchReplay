import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QWeightedRoot

Scalar entropy estimates behind the weighted square-root estimate
(formation.tex, lines 102–137), with the explicit constant `C = 4`,
and their extension to the spectral-data sums by nonnegative finite summation.
The matrix-level statements (Hilbert–Schmidt norms, the `ds/s` integration)
are not formalized here; only the scalar inequalities and the
weighted double sums `∑_{i,k} w_{ik} [ ... ]` with `w_{ik} = |⟨i,u_k⟩|^2 ≥ 0`.
-/

namespace QWeightedRoot

/-- First scalar estimate: `(√r - √p)^2 ≤ r log(r/p) - r + p` for `r ≥ 0`, `p > 0`. -/
theorem sq_sqrt_sub_le (r p : ℝ) (hr : 0 ≤ r) (hp : 0 < p) :
    (Real.sqrt r - Real.sqrt p) ^ 2 ≤ r * Real.log (r / p) - r + p := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero]
    have := Real.sq_sqrt hp.le
    nlinarith [this]
  · have ha : 0 < Real.sqrt r := Real.sqrt_pos.mpr h
    have hb : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
    have hra : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    have hpb : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
    generalize Real.sqrt r = a at ha hra ⊢
    generalize Real.sqrt p = b at hb hpb ⊢
    have hlog : Real.log (r / p) = 2 * Real.log (a / b) := by
      rw [← hra, ← hpb, ← div_pow, Real.log_pow]; norm_num
    have h2 : Real.log (a / b) = - Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    have h1 : Real.log (b / a) ≤ b / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb ha)
    have h0 : a * (b / a) = b := by
      rw [div_eq_mul_inv, mul_comm b, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    have h3 : a ^ 2 * (b / a) = a * b := by
      rw [sq, mul_assoc, h0]
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    rw [hlog, h2, ← hra, ← hpb]
    nlinarith [h3, h4]

/-- One-variable inequality: `|x| - 1/2 ≤ 4 (x - 1 + e^{-x})` for all real `x`. -/
theorem key_ineq (x : ℝ) : |x| - 1/2 ≤ 4 * (x - 1 + Real.exp (-x)) := by
  have hpos := Real.exp_pos (-x)
  rcases le_or_gt x (-1/2) with h1 | h1
  · rw [abs_of_neg (by linarith)]
    have e1 : (1:ℝ)/2 + 1 ≤ Real.exp (1/2) := Real.add_one_le_exp _
    have e2 : (-x - 1/2) + 1 ≤ Real.exp (-x - 1/2) := Real.add_one_le_exp _
    have e3 : Real.exp (-x) = Real.exp (1/2) * Real.exp (-x - 1/2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hy : 0 ≤ -x - 1/2 + 1 := by linarith
    have e4 : (3/2) * (-x - 1/2 + 1) ≤ Real.exp (1/2) * Real.exp (-x - 1/2) :=
      mul_le_mul (by linarith) e2 hy (Real.exp_pos _).le
    linarith
  · have hlow : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp _
    rcases le_or_gt x (1/2) with h2 | h2
    · have habs : |x| ≤ 1/2 := abs_le.mpr ⟨by linarith, h2⟩
      linarith
    · rw [abs_of_pos (by linarith)]
      rcases le_or_gt x (3/2) with h3 | h3
      · have e1 : (-1:ℝ)/2 + 1 ≤ Real.exp (-1/2) := Real.add_one_le_exp _
        have e2 : (-x + 1/2) + 1 ≤ Real.exp (-x + 1/2) := Real.add_one_le_exp _
        have e3 : Real.exp (-x) = Real.exp (-1/2) * Real.exp (-x + 1/2) := by
          rw [← Real.exp_add]; congr 1; ring
        have e4 : (1/2) * (-x + 1/2 + 1) ≤ Real.exp (-1/2) * Real.exp (-x + 1/2) :=
          mul_le_mul (by linarith) e2 (by linarith) (Real.exp_pos _).le
        linarith
      · linarith

/-- Second scalar estimate with `C = 4`:
`r * max(|log(r/p)| - 1/2, 0) ≤ 4 (r log(r/p) - r + p)` for `r ≥ 0`, `p > 0`
(including `r = 0`). -/
theorem entropy_bound (r p : ℝ) (hr : 0 ≤ r) (hp : 0 < p) :
    r * max (|Real.log (r / p)| - 1/2) 0 ≤ 4 * (r * Real.log (r / p) - r + p) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
    linarith
  · have hx := key_ineq (Real.log (r / p))
    have he : Real.exp (-Real.log (r / p)) = p / r := by
      rw [Real.exp_neg, Real.exp_log (div_pos h hp), inv_div]
    rw [he] at hx
    have hnn : 0 ≤ Real.log (r / p) - 1 + p / r := by
      have := Real.add_one_le_exp (-Real.log (r / p))
      rw [he] at this
      linarith
    have hm : max (|Real.log (r / p)| - 1/2) 0 ≤ 4 * (Real.log (r / p) - 1 + p / r) :=
      max_le hx (by linarith)
    have hrp : r * (p / r) = p := by
      rw [div_eq_mul_inv, mul_comm p, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
    calc r * max (|Real.log (r / p)| - 1/2) 0
        ≤ r * (4 * (Real.log (r / p) - 1 + p / r)) := mul_le_mul_of_nonneg_left hm h.le
      _ = 4 * (r * Real.log (r / p) - r + r * (p / r)) := by ring
      _ = 4 * (r * Real.log (r / p) - r + p) := by rw [hrp]

/-- Spectral-data version of the first estimate: with nonnegative weights
`w i k` (e.g. `|⟨i,u_k⟩|^2`), eigenvalues `r k ≥ 0` of `ρ` and `p i > 0` of `τ`. -/
theorem spectral_first {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → κ → ℝ) (r : κ → ℝ) (p : ι → ℝ)
    (hw : ∀ i k, 0 ≤ w i k) (hr : ∀ k, 0 ≤ r k) (hp : ∀ i, 0 < p i) :
    ∑ i, ∑ k, w i k * (Real.sqrt (r k) - Real.sqrt (p i)) ^ 2 ≤
      ∑ i, ∑ k, w i k * (r k * Real.log (r k / p i) - r k + p i) := by
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro k _
  exact mul_le_mul_of_nonneg_left (sq_sqrt_sub_le _ _ (hr k) (hp i)) (hw i k)

/-- Spectral-data version of the second estimate with constant `4`. -/
theorem spectral_second {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → κ → ℝ) (r : κ → ℝ) (p : ι → ℝ)
    (hw : ∀ i k, 0 ≤ w i k) (hr : ∀ k, 0 ≤ r k) (hp : ∀ i, 0 < p i) :
    ∑ i, ∑ k, w i k * (r k * max (|Real.log (r k / p i)| - 1/2) 0) ≤
      4 * ∑ i, ∑ k, w i k * (r k * Real.log (r k / p i) - r k + p i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  have := mul_le_mul_of_nonneg_left (entropy_bound _ _ (hr k) (hp i)) (hw i k)
  calc w i k * (r k * max (|Real.log (r k / p i)| - 1/2) 0)
      ≤ w i k * (4 * (r k * Real.log (r k / p i) - r k + p i)) := this
    _ = 4 * (w i k * (r k * Real.log (r k / p i) - r k + p i)) := by ring

end QWeightedRoot

-- Scope: scalar first estimate (√r-√p)^2 ≤ r log(r/p) - r + p.
#print axioms QWeightedRoot.sq_sqrt_sub_le
-- Scope: one-variable inequality |x| - 1/2 ≤ 4(x - 1 + e^{-x}).
#print axioms QWeightedRoot.key_ineq
-- Scope: scalar second estimate with C = 4, including r = 0.
#print axioms QWeightedRoot.entropy_bound
-- Scope: weighted finite-sum (spectral data) form of the first estimate.
#print axioms QWeightedRoot.spectral_first
-- Scope: weighted finite-sum (spectral data) form of the second estimate, C = 4.
#print axioms QWeightedRoot.spectral_second
