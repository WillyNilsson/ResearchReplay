import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SevenHilbert: the symbolic `T ± C` identities

Scope: the purely algebraic part of the manuscript (lines 511–556).
The matrix input `Tr(AB) = q₂(1 + q₁q₃)` is taken as the defining formula
for the trace term in `T`. The quaternion-algebra and Hilbert-symbol
conclusions are outside the scope of this file.

Notation: `a = q₁q₂`, `b = q₂q₃`, `C = (a-1)(b-1)`,
`T = 2 q₂(1+q₁q₃) - (1+a)(1+b)` and `C̄ = (a⁻¹-1)(b⁻¹-1)`.
-/

namespace SevenHilbert

variable {K : Type*} [Field K]

/-- `T = 2 Tr(AB) - (1+a)(1+b)` with `Tr(AB) = q₂(1+q₁q₃)`. -/
def Tval (q1 q2 q3 : K) : K := 2 * (q2 * (1 + q1 * q3)) - (1 + q1 * q2) * (1 + q2 * q3)

/-- `C = (a-1)(b-1)`. -/
def Cval (q1 q2 q3 : K) : K := (q1 * q2 - 1) * (q2 * q3 - 1)

/-- `C̄ = (a⁻¹-1)(b⁻¹-1)`, the conjugate expressed using inverses. -/
def Cbar (q1 q2 q3 : K) : K := ((q1 * q2)⁻¹ - 1) * ((q2 * q3)⁻¹ - 1)

/-- `T - C = -2(1-q₂)(1-q₁q₂q₃)`. -/
theorem T_sub_C (q1 q2 q3 : K) :
    Tval q1 q2 q3 - Cval q1 q2 q3 = -2 * (1 - q2) * (1 - q1 * q2 * q3) := by
  unfold Tval Cval; ring

/-- `T + C = 2q₂(1-q₁)(1-q₃)`. -/
theorem T_add_C (q1 q2 q3 : K) :
    Tval q1 q2 q3 + Cval q1 q2 q3 = 2 * q2 * (1 - q1) * (1 - q3) := by
  unfold Tval Cval; ring

/-- Scope: main identity. Over any field of characteristic zero, if
`q₁q₂q₃q₄ = 1`, `q₁q₂ ≠ 1` and `q₂q₃ ≠ 1`, then
`(T² - C²)/C² = 4 ∏ⱼ(1-qⱼ) / (C C̄)`. -/
theorem main_identity [CharZero K] (q1 q2 q3 q4 : K)
    (h : q1 * q2 * q3 * q4 = 1) (ha : q1 * q2 ≠ 1) (hb : q2 * q3 ≠ 1) :
    (Tval q1 q2 q3 ^ 2 - Cval q1 q2 q3 ^ 2) / Cval q1 q2 q3 ^ 2
      = 4 * ((1 - q1) * (1 - q2) * (1 - q3) * (1 - q4))
          / (Cval q1 q2 q3 * Cbar q1 q2 q3) := by
  have hq1 : q1 ≠ 0 := by intro h0; rw [h0] at h; simp at h
  have hq2 : q2 ≠ 0 := by intro h0; rw [h0] at h; simp at h
  have hq3 : q3 ≠ 0 := by intro h0; rw [h0] at h; simp at h
  have ha0 : q1 * q2 ≠ 0 := mul_ne_zero hq1 hq2
  have hb0 : q2 * q3 ≠ 0 := mul_ne_zero hq2 hq3
  have hC : Cval q1 q2 q3 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  have hai : (q1 * q2)⁻¹ ≠ 1 := by
    intro h'
    apply ha
    have := inv_inv (q1 * q2)
    rw [h', inv_one] at this
    exact this.symm
  have hbi : (q2 * q3)⁻¹ ≠ 1 := by
    intro h'
    apply hb
    have := inv_inv (q2 * q3)
    rw [h', inv_one] at this
    exact this.symm
  have hCb : Cbar q1 q2 q3 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hai) (sub_ne_zero.mpr hbi)
  have e1 : ((q1 * q2)⁻¹ - 1) * (q1 * q2) = 1 - q1 * q2 := by
    rw [sub_mul, inv_mul_cancel₀ ha0, one_mul]
  have e2 : ((q2 * q3)⁻¹ - 1) * (q2 * q3) = 1 - q2 * q3 := by
    rw [sub_mul, inv_mul_cancel₀ hb0, one_mul]
  have hCC : Cval q1 q2 q3 * Cbar q1 q2 q3 * ((q1 * q2) * (q2 * q3))
      = Cval q1 q2 q3 ^ 2 := by
    unfold Cval Cbar
    linear_combination
      (q1 * q2 - 1) * (q2 * q3 - 1) * (((q2 * q3)⁻¹ - 1) * (q2 * q3)) * e1
      + (q1 * q2 - 1) * (q2 * q3 - 1) * (1 - q1 * q2) * e2
  have hT : Tval q1 q2 q3 ^ 2 - Cval q1 q2 q3 ^ 2
      = 4 * ((q1 * q2) * (q2 * q3)) * ((1 - q1) * (1 - q2) * (1 - q3) * (1 - q4)) := by
    unfold Tval Cval
    linear_combination (4 * q2 * (1 - q1) * (1 - q2) * (1 - q3)) * h
  rw [div_eq_div_iff (pow_ne_zero 2 hC) (mul_ne_zero hC hCb)]
  linear_combination (Cval q1 q2 q3 * Cbar q1 q2 q3) * hT
    + 4 * ((1 - q1) * (1 - q2) * (1 - q3) * (1 - q4)) * hCC

/-- Scope: nonvanishing. Under the hypotheses of `main_identity` and
`qⱼ ≠ 1` for all `j`, the quantity `(T² - C²)/C²` is nonzero. -/
theorem main_nonvanishing [CharZero K] (q1 q2 q3 q4 : K)
    (h : q1 * q2 * q3 * q4 = 1) (ha : q1 * q2 ≠ 1) (hb : q2 * q3 ≠ 1)
    (h1 : q1 ≠ 1) (h2 : q2 ≠ 1) (h3 : q3 ≠ 1) (h4 : q4 ≠ 1) :
    (Tval q1 q2 q3 ^ 2 - Cval q1 q2 q3 ^ 2) / Cval q1 q2 q3 ^ 2 ≠ 0 := by
  rw [main_identity q1 q2 q3 q4 h ha hb]
  have hai : (q1 * q2)⁻¹ ≠ 1 := by
    intro h'
    apply ha
    have := inv_inv (q1 * q2)
    rw [h', inv_one] at this
    exact this.symm
  have hbi : (q2 * q3)⁻¹ ≠ 1 := by
    intro h'
    apply hb
    have := inv_inv (q2 * q3)
    rw [h', inv_one] at this
    exact this.symm
  have hC : Cval q1 q2 q3 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  have hCb : Cbar q1 q2 q3 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hai) (sub_ne_zero.mpr hbi)
  have h4ne : (4 : K) ≠ 0 := by norm_num
  apply div_ne_zero _ (mul_ne_zero hC hCb)
  exact mul_ne_zero h4ne
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (Ne.symm h1)) (sub_ne_zero.mpr (Ne.symm h2)))
      (sub_ne_zero.mpr (Ne.symm h3))) (sub_ne_zero.mpr (Ne.symm h4)))

end SevenHilbert

#print axioms SevenHilbert.T_sub_C
#print axioms SevenHilbert.T_add_C
#print axioms SevenHilbert.main_identity
#print axioms SevenHilbert.main_nonvanishing
