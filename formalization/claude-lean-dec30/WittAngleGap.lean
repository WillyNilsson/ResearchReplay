import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# WittAngleGap

The key quantitative contradiction in the divergent lattice argument.
This is reduced to exact real scalars.

Interpretation of the scalars:
* `P = ‖p(x)‖`, `b = ‖q(x)‖`, `N = ‖N(x)‖`, `c = ‖q(y)‖`.
* `X` stands in for `‖p(x+θy)‖`, and `Y` for `‖q(x+θy)‖`.

The geometric inputs are isolated as hypotheses:
* Unit length gives `P^2 + b^2 + N^2 = 1`.
* Nullity gives `N^2 ≤ 2b`.
* The triangle inequalities give `X ≥ P - θ` and `Y ≥ θ c - b`.
* The angle condition, combined with `p·q = ‖N‖²/2 ≤ (√b+θ√c)²`, gives
  `κ X Y ≤ (√b + θ√c)^2`.
-/

namespace WittAngleGap

/-- Step 1: `P ≥ 1/2`. -/
theorem P_ge_half (P b c N δ : ℝ) (hc1 : c ≤ 1) (hc : 0 < c)
    (hunit : P ^ 2 + b ^ 2 + N ^ 2 = 1) (hnull : N ^ 2 ≤ 2 * b)
    (hbc : b ≤ δ ^ 2 * c) (hδ : 0 < δ) (hδ8 : δ < 1 / 8) (hP : 0 ≤ P) :
    1 / 2 ≤ P := by
  have hb0 : 0 ≤ b := by nlinarith [sq_nonneg N]
  have hd2 : δ ^ 2 < 1 / 64 := by nlinarith
  have hbd : b ≤ δ ^ 2 := by nlinarith
  have hb64 : b < 1 / 64 := by linarith
  have hP2 : 1 / 4 < P ^ 2 := by nlinarith
  by_contra h
  push_neg at h
  nlinarith

/-- Step 2: `X ≥ 1/4`. -/
theorem X_ge_quarter (P X θ δ : ℝ) (hP : 1 / 2 ≤ P) (hX : P - θ ≤ X)
    (hθ2 : θ ≤ 2 * δ) (hδ8 : δ < 1 / 8) : 1 / 4 ≤ X := by
  linarith

/-- Step 3: `Y ≥ δ c / 2`. -/
theorem Y_ge (b c Y θ δ : ℝ) (hc : 0 < c) (hbc : b ≤ δ ^ 2 * c)
    (hδ : 0 < δ) (hδ8 : δ < 1 / 8) (hθ1 : δ ≤ θ) (hY : θ * c - b ≤ Y) :
    δ * c / 2 ≤ Y := by
  have h1 : δ * c ≤ θ * c := mul_le_mul_of_nonneg_right hθ1 hc.le
  have h2 : δ * (δ * c) ≤ 1 / 2 * (δ * c) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (mul_pos hδ hc))
  nlinarith

/-- Step 4: the constant 9, namely `(√b + θ√c)^2 ≤ 9 δ^2 c`. -/
theorem nine_bound (b c θ δ : ℝ) (hc : 0 < c) (hbc : b ≤ δ ^ 2 * c)
    (hδ : 0 < δ) (hθ1 : δ ≤ θ) (hθ2 : θ ≤ 2 * δ) :
    (Real.sqrt b + θ * Real.sqrt c) ^ 2 ≤ 9 * δ ^ 2 * c := by
  have s0 := Real.sqrt_nonneg b
  have s1 := Real.sqrt_nonneg c
  have hsb : Real.sqrt b ≤ δ * Real.sqrt c := by
    have h := Real.sqrt_le_sqrt hbc
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le] at h
    exact h
  have hθc : θ * Real.sqrt c ≤ 2 * δ * Real.sqrt c :=
    mul_le_mul_of_nonneg_right hθ2 s1
  have h : Real.sqrt b + θ * Real.sqrt c ≤ 3 * δ * Real.sqrt c := by linarith
  have hnn : 0 ≤ Real.sqrt b + θ * Real.sqrt c :=
    add_nonneg s0 (mul_nonneg (by linarith) s1)
  calc (Real.sqrt b + θ * Real.sqrt c) ^ 2
      = (Real.sqrt b + θ * Real.sqrt c) * (Real.sqrt b + θ * Real.sqrt c) := by ring
    _ ≤ (3 * δ * Real.sqrt c) * (3 * δ * Real.sqrt c) :=
        mul_le_mul h h hnn (by linarith)
    _ = 9 * δ ^ 2 * (Real.sqrt c) ^ 2 := by ring
    _ = 9 * δ ^ 2 * c := by rw [Real.sq_sqrt hc.le]

/-- Main theorem.

Scope: this is the exact scalar contradiction of the divergent lattice argument
(stability.tex, lines 448–469). Under the stated hypotheses no such
configuration exists. The geometric inputs (unit length, nullity, triangle
inequalities and the angle condition) are taken as the scalar hypotheses listed. -/
theorem witt_angle_gap (P b c N X Y δ θ κ : ℝ)
    (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hc : 0 < c)
    (hunit : P ^ 2 + b ^ 2 + N ^ 2 = 1) (hnull : N ^ 2 ≤ 2 * b)
    (hbc : b ≤ δ ^ 2 * c)
    (hδ : 0 < δ) (hδ8 : δ < 1 / 8) (hκ : 72 * δ < κ)
    (hθ1 : δ ≤ θ) (hθ2 : θ ≤ 2 * δ)
    (hX : P - θ ≤ X) (hY : θ * c - b ≤ Y)
    (hangle : κ * X * Y ≤ (Real.sqrt b + θ * Real.sqrt c) ^ 2)
    (hP : 0 ≤ P) : False := by
  have _hb1 := hb1
  have hPh := P_ge_half P b c N δ hc1 hc hunit hnull hbc hδ hδ8 hP
  have hXq := X_ge_quarter P X θ δ hPh hX hθ2 hδ8
  have hYd := Y_ge b c Y θ δ hc hbc hδ hδ8 hθ1 hY
  have h9 := nine_bound b c θ δ hc hbc hδ hθ1 hθ2
  have hXY : 1 / 4 * (δ * c / 2) ≤ X * Y :=
    mul_le_mul hXq hYd (by nlinarith [mul_pos hδ hc]) (by linarith)
  have hk : κ * (1 / 4 * (δ * c / 2)) ≤ κ * (X * Y) :=
    mul_le_mul_of_nonneg_left hXY (by linarith)
  have hpos : 0 < δ * c * (κ - 72 * δ) := mul_pos (mul_pos hδ hc) (sub_pos.2 hκ)
  have hassoc : κ * X * Y = κ * (X * Y) := by ring
  nlinarith

end WittAngleGap

#print axioms WittAngleGap.witt_angle_gap
