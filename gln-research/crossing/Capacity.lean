import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar core of the weighted capacity test.  p,q are diagonal lengths.
h,v are sums of opposite side lengths, sorted with h ≥ v where indicated.
The CAT(0) four-point inequalities and the spectral tensor results are inputs,
not axioms or claims of this file.  No imported research repositories.
-/

set_option autoImplicit false
noncomputable section

namespace CrossingComparison

/-- Add the two Reshetnyak inequalities. -/
theorem combineQuad {a b c d p q : ℝ}
    (h₁ : p^2 + q^2 ≤ a^2 + c^2 + 2*b*d)
    (h₂ : p^2 + q^2 ≤ b^2 + d^2 + 2*a*c) :
    (p+q)^2 + (p-q)^2 ≤ (a+c)^2 + (b+d)^2 := by
  nlinarith

/-- The diagonal difference is at most the sum of either opposite pair.
These inputs are just the triangle inequalities along a detour. -/
theorem detour {p q a c : ℝ} (h₁ : p ≤ a + q + c)
    (h₂ : q ≤ a + p + c) : (p-q)^2 ≤ (a+c)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ a+c-(p-q) by linarith)
    (show 0 ≤ a+c+(p-q) by linarith)]

/-- Subtracting the excess of the longer pair leaves a vector of
Euclidean length at most sqrt(2) times the shorter pair. -/
theorem clip {x y h v : ℝ} (hv : 0 ≤ v) (hh : v ≤ h)
    (hball : x^2 + y^2 ≤ h^2 + v^2) (hy : y^2 ≤ v^2) :
    (max 0 (x - (h-v)))^2 + y^2 ≤ 2*v^2 := by
  rcases le_total (x-(h-v)) 0 with hneg|hpos
  · rw [max_eq_left hneg]
    nlinarith [sq_nonneg v]
  rw [max_eq_right hpos]
  rcases le_total x h with hx|hx
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hv hpos)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hx)]

/-- The support bound, obtained from Cauchy-Schwarz in two coordinates. -/
theorem support {p q h v A B R : ℝ} (hv : 0 ≤ v) (hh : v ≤ h)
    (hball : (p+q)^2 + (p-q)^2 ≤ h^2 + v^2) (hy : (p-q)^2 ≤ v^2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hR2 : R^2 = A^2 + B^2) :
    A*p + B*q ≤ ((A+B)/2)*(h-v) + R*v := by
  let e := max 0 (p+q - (h-v))
  have he : p+q-(h-v) ≤ e := le_max_right _ _
  have hill : e^2 + (p-q)^2 ≤ 2*v^2 := clip hv hh hball hy
  have sq : ((A+B)*e + (A-B)*(p-q))^2 ≤ (2*R*v)^2 := by
    calc
      _ ≤ ((A+B)^2 + (A-B)^2) * (e^2 + (p-q)^2) := by
        nlinarith only [sq_nonneg ((A+B)*(p-q) - (A-B)*e)]
      _ ≤ ((A+B)^2 + (A-B)^2) * (2*v^2) :=
        mul_le_mul_of_nonneg_left hill (add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (2*R*v)^2 := by
        rw [show (A+B)^2 + (A-B)^2 = 2*R^2 by rw [hR2]; ring]
        ring
  have pos : 0 ≤ 2*R*v := mul_nonneg (by linarith) hv
  have bound : (A+B)*e + (A-B)*(p-q) ≤ 2*R*v := by
    by_contra! h
    nlinarith only [sq, mul_pos (sub_pos.mpr h) (show 0 < (A+B)*e +
        (A-B)*(p-q) + 2*R*v by linarith)]
  linarith only [bound, mul_le_mul_of_nonneg_left he (add_nonneg hA hB)]

/-- A rank-cut test and one Euclidean test suffice for all eligible metrics.
u,v below are sums of lengths, not bit counts. -/
theorem capacity {p q u v A B R a b s : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hball : (p+q)^2 + (p-q)^2 ≤ u^2 + v^2)
    (hyu : (p-q)^2 ≤ u^2) (hyv : (p-q)^2 ≤ v^2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hR2 : R^2 = A^2 + B^2)
    (cut : (A+B)/2 ≤ s + min a b) (plane : R ≤ s + a + b) :
    A*p + B*q ≤ s*max u v + a*u + b*v := by
  rcases le_total v u with huv|huv
  · rw [max_eq_left huv]
    have hc : (A+B)/2 ≤ s+a := cut.trans (by linarith [min_le_left a b])
    linarith only [support hv huv hball hyv hA hB hR hR2,
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr huv),
      mul_le_mul_of_nonneg_right plane hv]
  · rw [max_eq_right huv]
    have hc : (A+B)/2 ≤ s+b := cut.trans (by linarith [min_le_right a b])
    rw [add_comm (u^2) (v^2)] at hball
    linarith only [support hu huv hball hyu hA hB hR hR2,
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr huv),
      mul_le_mul_of_nonneg_right plane hu]

/-- The rhombus inequality for equal allowances is equivalent to the claimed cutoff. -/
theorem threshold (t : ℝ) :
    Real.sqrt 2 * (1-t) ≤ 1+2*t ↔ (3*Real.sqrt 2 - 4)/2 ≤ t := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 + 2 := by linarith [Real.sqrt_nonneg 2]
  have hm : ((3*Real.sqrt 2 - 4)/2 ≤ t) ↔
      (Real.sqrt 2+2)*((3*Real.sqrt 2 - 4)/2) ≤ (Real.sqrt 2+2)*t :=
    (mul_le_mul_iff_right₀ hpos).symm
  rw [hm]
  constructor <;> intro h <;> nlinarith only [hs,h]

/-- The extra wire capacity above the critical value is sufficient
when all six edges have the same additive allowance. -/
theorem equalCapacity {p q u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hball : (p+q)^2 + (p-q)^2 ≤ u^2 + v^2)
    (hyu : (p-q)^2 ≤ u^2) (hyv : (p-q)^2 ≤ v^2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hc : (3*Real.sqrt 2 - 4)/2 ≤ t) :
    p + q ≤ max u v + t*(u+v+p+q) := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hr : 0 ≤ Real.sqrt 2 * (1-t) := mul_nonneg (Real.sqrt_nonneg _) ht'
  have hs : (Real.sqrt 2 * (1-t))^2 = (1-t)^2 + (1-t)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hh := capacity (s:=1) (a:=t) (b:=t) hu hv hball hyu hyv ht' ht' hr hs
    (by rw [min_self]; linarith) (by linarith only [(threshold t).mpr hc])
  linarith only [hh]

#print axioms equalCapacity
#print axioms combineQuad
#print axioms detour
#print axioms clip
#print axioms support
#print axioms capacity
#print axioms threshold
end CrossingComparison
