import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SevenValuation

Formalization of the two-variable valuation condition (seven.tex, lines 183–218)
and the threshold formulas (2) (lines 232–247).

Modelling conventions (stated precisely, taken from the excerpt):
* On the divisor with valuation vector `(r,s)`, `r*a = s*b`, the order of
  `z^l t^m dz dt` is the integer `r(l+1)+s(m+1)-1` (formula quoted in the text;
  its derivation by monomial substitution in blowup charts is not formalized).
* Non-cancellation: a monomial substitution sends exponents `(l,m)` to the pair
  (weight, companion Laurent exponent) `(r*l+s*m, p*l+q*m)`; we show this map is
  injective whenever the substitution determinant `r*q - s*p` is nonzero.
* For formula (2) we model the Laurent exponent at a marked point as
  `(ord g) - r_ij`, with `ord g = l` at a zero (`n_ij > 0`, `a = n_ij`) and
  `ord g = l + n_ij` at a pole (`n_ij < 0`, `b = |n_ij|`).
-/

namespace SevenValuation

/-- Scope: integer form. Nonnegative order `r(l+1)+s(m+1)-1 ≥ 0` is equivalent
to the cross-multiplied strict threshold `b(l+1)+a(m+1) > 0`, given `r*a = s*b`
and positivity of `r,s,a,b`. The strict "-1" is absorbed by integrality. -/
theorem order_nonneg_iff_cross (r s a b l m : ℤ) (_hr : 0 < r) (hs : 0 < s)
    (ha : 0 < a) (_hb : 0 < b) (h : r * a = s * b) :
    0 ≤ r * (l + 1) + s * (m + 1) - 1 ↔ 0 < b * (l + 1) + a * (m + 1) := by
  have key : a * (r * (l + 1) + s * (m + 1)) = s * (b * (l + 1) + a * (m + 1)) := by
    linear_combination (l + 1) * h
  constructor
  · intro h1
    have hp : 0 < r * (l + 1) + s * (m + 1) := by linarith
    have hpos : 0 < a * (r * (l + 1) + s * (m + 1)) := mul_pos ha hp
    rw [key] at hpos
    by_contra hc
    push_neg at hc
    have h3 := mul_le_mul_of_nonneg_left hc hs.le
    rw [mul_zero] at h3
    linarith
  · intro h2
    have hpos : 0 < a * (r * (l + 1) + s * (m + 1)) := by
      rw [key]; exact mul_pos hs h2
    have hp : 0 < r * (l + 1) + s * (m + 1) := by
      by_contra hc
      push_neg at hc
      have h3 := mul_le_mul_of_nonneg_left hc ha.le
      rw [mul_zero] at h3
      linarith
    have h4 := Int.add_one_le_iff.mpr hp
    linarith

/-- Scope: the rational form (1), `(l+1)/a > -(m+1)/b`, is equivalent to the
cross-multiplied strict threshold `b(l+1)+a(m+1) > 0` for `a,b > 0`. -/
theorem condition1_iff_cross (a b l m : ℤ) (ha : 0 < a) (hb : 0 < b) :
    ((l : ℝ) + 1) / (a : ℝ) > -((m : ℝ) + 1) / (b : ℝ) ↔
      0 < b * (l + 1) + a * (m + 1) := by
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 : (a : ℝ)⁻¹ * (a : ℝ) = 1 := inv_mul_cancel₀ (ne_of_gt ha')
  have h2 : (b : ℝ)⁻¹ * (b : ℝ) = 1 := inv_mul_cancel₀ (ne_of_gt hb')
  have hD : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha' hb'
  have e : (((l : ℝ) + 1) / (a : ℝ) - (-((m : ℝ) + 1) / (b : ℝ))) * ((a : ℝ) * (b : ℝ))
      = (b : ℝ) * ((l : ℝ) + 1) + (a : ℝ) * ((m : ℝ) + 1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination ((l : ℝ) + 1) * (b : ℝ) * h1 + ((m : ℝ) + 1) * (a : ℝ) * h2
  have hX : (0 : ℝ) < (b : ℝ) * ((l : ℝ) + 1) + (a : ℝ) * ((m : ℝ) + 1) ↔
      0 < b * (l + 1) + a * (m + 1) := by
    constructor <;> intro hh <;> exact_mod_cast hh
  rw [← hX, gt_iff_lt]
  constructor
  · intro hlt
    have hs : 0 < ((l : ℝ) + 1) / (a : ℝ) - (-((m : ℝ) + 1) / (b : ℝ)) := by linarith
    have := mul_pos hs hD
    rw [e] at this
    exact this
  · intro hpos
    by_contra hc
    push_neg at hc
    have hs : ((l : ℝ) + 1) / (a : ℝ) - (-((m : ℝ) + 1) / (b : ℝ)) ≤ 0 := by linarith
    have h3 := mul_le_mul_of_nonneg_right hs hD.le
    rw [zero_mul, e] at h3
    linarith

/-- Scope: combined statement — nonnegative order on the divisor `(r,s)` is
equivalent to condition (1) of the manuscript. -/
theorem order_nonneg_iff_condition1 (r s a b l m : ℤ) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (h : r * a = s * b) :
    0 ≤ r * (l + 1) + s * (m + 1) - 1 ↔
      ((l : ℝ) + 1) / (a : ℝ) > -((m : ℝ) + 1) / (b : ℝ) := by
  rw [order_nonneg_iff_cross r s a b l m hr hs ha hb h, condition1_iff_cross a b l m ha hb]

/-- Scope: impossibility of cancellation. If two exponent pairs have equal weight
`r*l+s*m` and equal companion Laurent exponent `p*l+q*m`, and the substitution
determinant `r*q - s*p` is nonzero, then the exponents coincide. -/
theorem no_cancellation (r s p q l m l' m' : ℤ) (hdet : r * q - s * p ≠ 0)
    (hw : r * l + s * m = r * l' + s * m')
    (hc : p * l + q * m = p * l' + q * m') :
    l = l' ∧ m = m' := by
  have e1 : (r * q - s * p) * (l - l') = 0 := by
    linear_combination q * hw - s * hc
  have e2 : (r * q - s * p) * (m - m') = 0 := by
    linear_combination r * hc - p * hw
  constructor
  · rcases mul_eq_zero.mp e1 with h0 | h0
    · exact absurd h0 hdet
    · linarith
  · rcases mul_eq_zero.mp e2 with h0 | h0
    · exact absurd h0 hdet
    · linarith

/-- Scope: formula (2), upper threshold at a zero (`n > 0`): with Laurent
exponent `l - r` and `a = n`, the left side of (1) equals `(1 - r + l)/n`. -/
theorem upper_threshold_formula (n rr l : ℤ) :
    (((l - rr : ℤ) : ℝ) + 1) / (n : ℝ) = (1 - (rr : ℝ) + (l : ℝ)) / (n : ℝ) := by
  push_cast
  ring

/-- Scope: formula (2), lower threshold at a pole (`n < 0`): with Laurent
exponent `(l + n) - r` and `b = |n|`, the right side of (1) equals
`(|n| - 1 + r - l)/|n|`. -/
theorem lower_threshold_formula (n rr l : ℤ) (hn : n < 0) :
    -((((l + n) - rr : ℤ) : ℝ) + 1) / (((|n| : ℤ)) : ℝ)
      = ((((|n| : ℤ)) : ℝ) - 1 + (rr : ℝ) - (l : ℝ)) / (((|n| : ℤ)) : ℝ) := by
  rw [abs_of_neg hn]
  push_cast
  ring

end SevenValuation

#print axioms SevenValuation.order_nonneg_iff_cross
#print axioms SevenValuation.condition1_iff_cross
#print axioms SevenValuation.order_nonneg_iff_condition1
#print axioms SevenValuation.no_cancellation
#print axioms SevenValuation.upper_threshold_formula
#print axioms SevenValuation.lower_threshold_formula
