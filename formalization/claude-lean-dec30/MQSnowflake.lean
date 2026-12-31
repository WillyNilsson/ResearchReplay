import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MQSnowflake

/-- Auxiliary: `2^(-2q)` raised to `1/q` equals `1/4` for `q > 0`. -/
lemma quarter_eq (q : ℝ) (hq0 : 0 < q) :
    (1/4 : ℝ) = ((2:ℝ) ^ (-2 * q)) ^ (1 / q) := by
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h : -2 * q * (1 / q) = -2 := by
    rw [mul_assoc, mul_one_div_cancel hq0.ne', mul_one]
  rw [h, Real.rpow_neg (by norm_num), Real.rpow_two]
  norm_num

-- Scope: sharp lower constant calculation from the snowflake sharpness argument.
-- For real `2 ≤ p ≤ q` and a positive integer `n` with `q/p ≤ n ≤ q/p + 1`
-- (all endpoint cases included), `(2^(-n)/4)^(1/q) * n^(1/p) ≥ (q/p)^(1/p)/4`,
-- with all powers given by `Real.rpow`.
theorem lower_constant (p q : ℝ) (n : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hn : 0 < n)
    (h1 : q / p ≤ (n:ℝ)) (h2 : (n:ℝ) ≤ q / p + 1) :
    (q / p) ^ (1 / p) / 4 ≤ ((2:ℝ) ^ (-(n:ℝ)) / 4) ^ (1 / q) * (n:ℝ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ q / p := div_nonneg hq0.le hp0.le
  have hr : q / p * p = q := div_mul_cancel₀ q hp0.ne'
  have hrle : q / p ≤ q / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp hr0]
  have key : (1/4 : ℝ) ≤ ((2:ℝ) ^ (-(n:ℝ)) / 4) ^ (1 / q) := by
    have e1 : (2:ℝ) ^ (-(n:ℝ)) / 4 = (2:ℝ) ^ (-(n:ℝ) - 2) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_two]
      norm_num
    rw [quarter_eq q hq0, e1]
    apply Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _)
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
    · exact div_nonneg zero_le_one hq0.le
  have hB : (q / p) ^ (1 / p) ≤ (n:ℝ) ^ (1 / p) :=
    Real.rpow_le_rpow hr0 h1 (div_nonneg zero_le_one hp0.le)
  have hC : 0 ≤ (q / p) ^ (1 / p) := Real.rpow_nonneg hr0 _
  have hm := mul_le_mul key hB hC (le_trans (by norm_num) key)
  linarith

-- Scope: the reversible spectral inequality `1 - z^k ≤ k (1 - z)` for real
-- `z ∈ [-1, 1]` and every integer `k ≥ 0` (represented as `k : ℕ`).
theorem spectral_ineq (z : ℝ) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) (k : ℕ) :
    1 - z ^ k ≤ (k:ℝ) * (1 - z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have habs : |z| ≤ 1 := abs_le.mpr ⟨hz1, hz2⟩
    have hzk : z ^ k ≤ 1 := by
      have h := pow_le_one₀ (n := k) (abs_nonneg z) habs
      rw [← abs_pow] at h
      exact le_trans (le_abs_self _) h
    have hz0 : 0 ≤ 1 - z := by linarith
    have hm := mul_le_mul_of_nonneg_right hzk hz0
    rw [pow_succ]
    push_cast
    nlinarith [ih, hm]

#print axioms MQSnowflake.lower_constant
#print axioms MQSnowflake.spectral_ineq

end MQSnowflake
