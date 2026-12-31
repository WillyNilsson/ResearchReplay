import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MumfordCubicNorm

Algebraic identities around the cubic `x^3 - 3x + 1 = 0` (Section 6 of the manuscript).

All results hold in an arbitrary field `K` of characteristic zero. We only need `3 ≠ 0`.

The arithmetic statements (unramifiedness, the quaternion norm criterion, the parity of
ramified places) are not formalized here. Only the exact field identities they rely on
are proved.
-/

namespace MumfordCubicNorm

variable {K : Type*} [Field K]

theorem three_ne_zero_of_charZero [CharZero K] : (3 : K) ≠ 0 := by
  have h : ((3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by norm_num)
  simpa using h

/-- A root `r` of the cubic is never equal to `r^2 - 2`. -/
theorem root_ne_sq_sub_two [CharZero K] (r : K) (hr : r ^ 3 - 3 * r + 1 = 0) :
    r ≠ r ^ 2 - 2 := by
  intro h
  have h3 : (3 : K) = 0 := by linear_combination hr + (r + 1) * h
  exact three_ne_zero_of_charZero h3

/- Scope: for x a root of X^3-3X+1 in a char-0 field, y = x^2-2 and z = y^2-2 are roots;
   the cycle closes (z^2-2 = x); Vieta relations hold; x,y,z are pairwise distinct;
   and the norm product ∏ (r^2 - r - 1) equals 1. -/
theorem cubic_roots_and_norm [CharZero K] (x y z : K)
    (hx : x ^ 3 - 3 * x + 1 = 0) (hy : y = x ^ 2 - 2) (hz : z = y ^ 2 - 2) :
    y ^ 3 - 3 * y + 1 = 0 ∧ z ^ 3 - 3 * z + 1 = 0 ∧ z ^ 2 - 2 = x ∧
    x + y + z = 0 ∧ x * y + y * z + z * x = -3 ∧ x * y * z = -1 ∧
    x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
    (x ^ 2 - x - 1) * (y ^ 2 - y - 1) * (z ^ 2 - z - 1) = 1 := by
  have hy3 : y ^ 3 - 3 * y + 1 = 0 := by
    linear_combination (y ^ 2 + y * (x ^ 2 - 2) + (x ^ 2 - 2) ^ 2 - 3) * hy
      + (x ^ 3 - 3 * x - 1) * hx
  have hz3 : z ^ 3 - 3 * z + 1 = 0 := by
    linear_combination (z ^ 2 + z * (y ^ 2 - 2) + (y ^ 2 - 2) ^ 2 - 3) * hz
      + (y ^ 3 - 3 * y - 1) * hy3
  have hsum : x + y + z = 0 := by
    linear_combination hz + (y + x ^ 2 - 1) * hy + x * hx
  have hcyc : z ^ 2 - 2 = x := by
    linear_combination (z - x - y) * hsum + (2 * x + y + x ^ 2 - 2) * hy + (x + 2) * hx
  have hq : x ^ 2 + x * y + y ^ 2 = 3 := by
    linear_combination (x + y + x ^ 2 - 2) * hy + (x + 1) * hx
  have he2 : x * y + y * z + z * x = -3 := by
    linear_combination (x + y) * hsum - hq
  have hp : x * y * (x + y) = 1 := by
    linear_combination x * (y + x ^ 2 - 2 + x) * hy + (x ^ 2 + x - 1) * hx
  have he3 : x * y * z = -1 := by
    linear_combination x * y * hsum - hp
  have hxy : x ≠ y := by
    have h := root_ne_sq_sub_two x hx
    rwa [← hy] at h
  have hyz : y ≠ z := by
    have h := root_ne_sq_sub_two y hy3
    rwa [← hz] at h
  have hzx : z ≠ x := by
    have h := root_ne_sq_sub_two z hz3
    rwa [hcyc] at h
  have hfy : y ^ 2 - y - 1 = -2 * x ^ 2 - x + 5 := by
    linear_combination -hz + hsum - 2 * hy
  have hfz : z ^ 2 - z - 1 = x ^ 2 + 2 * x - 1 := by
    linear_combination hcyc + hy - hsum
  have hnorm : (x ^ 2 - x - 1) * (y ^ 2 - y - 1) * (z ^ 2 - z - 1) = 1 := by
    linear_combination (x ^ 2 - x - 1) * (z ^ 2 - z - 1) * hfy
      + (x ^ 2 - x - 1) * (-2 * x ^ 2 - x + 5) * hfz
      + (-2 * x ^ 3 - 3 * x ^ 2 + 6 * x + 4) * hx
  exact ⟨hy3, hz3, hcyc, hsum, he2, he3, hxy, hyz, hzx, hnorm⟩

/- Scope: for x a root of X^3-3X+1 in a char-0 field, d = x^2-4 ≠ 0,
   Δ = 3x^2 - x^3 - 4 = 3(x^2-x-1), and Δ / (-(x+1)/(x+2)) = (x-2)^2 (x+2)
   (the denominators x+1, x+2 being nonzero). -/
theorem discriminant_identities [CharZero K] (x : K) (hx : x ^ 3 - 3 * x + 1 = 0) :
    x ^ 2 - 4 ≠ 0 ∧
    3 * x ^ 2 - x ^ 3 - 4 = 3 * (x ^ 2 - x - 1) ∧
    x + 1 ≠ 0 ∧ x + 2 ≠ 0 ∧
    (3 * x ^ 2 - x ^ 3 - 4) / (-(x + 1) / (x + 2)) = (x - 2) ^ 2 * (x + 2) := by
  have hd : x ^ 2 - 4 ≠ 0 := by
    intro hd
    have h3 : (3 : K) = 0 := by
      linear_combination (x - 1) * hx - (x ^ 2 - x + 1) * hd
    exact three_ne_zero_of_charZero h3
  have hΔ : 3 * x ^ 2 - x ^ 3 - 4 = 3 * (x ^ 2 - x - 1) := by
    linear_combination (-1 : K) * hx
  have h1 : x + 1 ≠ 0 := by
    intro h
    have h3 : (3 : K) = 0 := by
      linear_combination hx - (x ^ 2 - x - 2) * h
    exact three_ne_zero_of_charZero h3
  have h2 : x + 2 ≠ 0 := by
    intro h
    have h0 : (1 : K) = 0 := by
      linear_combination (x - 1) ^ 2 * h - hx
    exact one_ne_zero h0
  have hratio : (3 * x ^ 2 - x ^ 3 - 4) / (-(x + 1) / (x + 2)) = (x - 2) ^ 2 * (x + 2) := by
    have hne : -(x + 1) / (x + 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h2
    rw [div_eq_iff hne, div_eq_mul_inv]
    have hinv : (x + 2) * (x + 2)⁻¹ = 1 := mul_inv_cancel₀ h2
    linear_combination (x - 2) ^ 2 * (x + 1) * hinv
  exact ⟨hd, hΔ, h1, h2, hratio⟩

end MumfordCubicNorm

#print axioms MumfordCubicNorm.cubic_roots_and_norm
#print axioms MumfordCubicNorm.discriminant_identities
