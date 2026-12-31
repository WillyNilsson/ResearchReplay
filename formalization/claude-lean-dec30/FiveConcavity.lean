import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FiveConcavity

This file formalizes the concavity step of the five-point / odd-cycle argument
(the inequality `f(1) ≥ (1 - 1/u*) f(0) + f(u*)/u*`).

* The scalar geometric mean is concave on pairs of nonnegative pairs (`gm_concave`).
* The square root is concave on `[0, ∞)` (`sqrt_concave`).
* The squared norm
  `Fsq(u) = u A² + B²(1 - u x²) + C²(1 - u y²) + 2BC √((1 - u x²)(1 - u y²))`
  satisfies Jensen's inequality along any admissible segment (`Fsq_jensen`).
* The norm `F = √Fsq` also satisfies Jensen's inequality (`F_jensen`).
* This yields the endpoint comparison `F 1 ≥ (1 - 1/u*) F 0 + F(u*)/u*`, with `F 0 = B + C`.
* The same holds for finite sums of such norms (`sum_F_jensen`, `sum_F_comparison`).

Here a parameter `u` is *admissible* if `0 ≤ u`, `0 ≤ 1 - u x²` and `0 ≤ 1 - u y²`.
Concavity is never assumed. It is proved from the definitions.
-/

namespace FiveConcavity

/-- If `0 ≤ x` and `x² ≤ y`, then `x ≤ √y`. -/
lemma le_sqrt_of_sq_le' {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y :=
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt y := Real.sqrt_le_sqrt h

/-- Concavity of the geometric mean on the nonnegative quadrant. -/
theorem gm_concave {a b c d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.sqrt (a * b) + (1 - t) * Real.sqrt (c * d)
      ≤ Real.sqrt ((t * a + (1 - t) * c) * (t * b + (1 - t) * d)) := by
  have hs : 0 ≤ 1 - t := by linarith
  have key : ∀ ra rb rc rd : ℝ,
      (t * (ra * rb) + (1 - t) * (rc * rd)) ^ 2
        ≤ (t * ra ^ 2 + (1 - t) * rc ^ 2) * (t * rb ^ 2 + (1 - t) * rd ^ 2) := by
    intro ra rb rc rd
    nlinarith [mul_nonneg (mul_nonneg ht0 hs) (sq_nonneg (ra * rd - rb * rc))]
  rw [Real.sqrt_mul ha, Real.sqrt_mul hc]
  apply le_sqrt_of_sq_le'
  · exact add_nonneg (mul_nonneg ht0 (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)))
      (mul_nonneg hs (mul_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg d)))
  · have h := key (Real.sqrt a) (Real.sqrt b) (Real.sqrt c) (Real.sqrt d)
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd] at h
    linarith

/-- Concavity of the square root on `[0, ∞)`. -/
theorem sqrt_concave {P0 P1 t : ℝ} (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.sqrt P1 + (1 - t) * Real.sqrt P0 ≤ Real.sqrt (t * P1 + (1 - t) * P0) := by
  have hs : 0 ≤ 1 - t := by linarith
  have key : ∀ r0 r1 : ℝ, (t * r1 + (1 - t) * r0) ^ 2 ≤ t * r1 ^ 2 + (1 - t) * r0 ^ 2 := by
    intro r0 r1
    nlinarith [mul_nonneg (mul_nonneg ht0 hs) (sq_nonneg (r1 - r0))]
  apply le_sqrt_of_sq_le'
  · exact add_nonneg (mul_nonneg ht0 (Real.sqrt_nonneg _)) (mul_nonneg hs (Real.sqrt_nonneg _))
  · have h := key (Real.sqrt P0) (Real.sqrt P1)
    rw [Real.sq_sqrt h0, Real.sq_sqrt h1] at h
    exact h

/-- The squared norm of one pair, after the coordinates are scaled by `√u`. -/
noncomputable def Fsq (A B C x y u : ℝ) : ℝ :=
  u * A ^ 2 + B ^ 2 * (1 - u * x ^ 2) + C ^ 2 * (1 - u * y ^ 2)
    + 2 * B * C * Real.sqrt ((1 - u * x ^ 2) * (1 - u * y ^ 2))

/-- The norm of one pair. -/
noncomputable def F (A B C x y u : ℝ) : ℝ := Real.sqrt (Fsq A B C x y u)

lemma Fsq_nonneg (A B C x y u : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hp : 0 ≤ 1 - u * x ^ 2) (hq : 0 ≤ 1 - u * y ^ 2) : 0 ≤ Fsq A B C x y u := by
  unfold Fsq
  have h1 := mul_nonneg hu (sq_nonneg A)
  have h2 := mul_nonneg (sq_nonneg B) hp
  have h3 := mul_nonneg (sq_nonneg C) hq
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB) hC)
    (Real.sqrt_nonneg ((1 - u * x ^ 2) * (1 - u * y ^ 2)))
  linarith

/-- Pairwise concavity step for the squared norm. Jensen holds along an admissible segment. -/
theorem Fsq_jensen (A B C x y u0 u1 t : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp0 : 0 ≤ 1 - u0 * x ^ 2) (hq0 : 0 ≤ 1 - u0 * y ^ 2)
    (hp1 : 0 ≤ 1 - u1 * x ^ 2) (hq1 : 0 ≤ 1 - u1 * y ^ 2) :
    t * Fsq A B C x y u1 + (1 - t) * Fsq A B C x y u0
      ≤ Fsq A B C x y (t * u1 + (1 - t) * u0) := by
  unfold Fsq
  have hgm := gm_concave hp1 hq1 hp0 hq0 ht0 ht1
  have e : (1 - (t * u1 + (1 - t) * u0) * x ^ 2) * (1 - (t * u1 + (1 - t) * u0) * y ^ 2)
      = (t * (1 - u1 * x ^ 2) + (1 - t) * (1 - u0 * x ^ 2))
        * (t * (1 - u1 * y ^ 2) + (1 - t) * (1 - u0 * y ^ 2)) := by ring
  rw [e]
  have hBC : 0 ≤ 2 * B * C := mul_nonneg (mul_nonneg (by norm_num) hB) hC
  nlinarith [mul_le_mul_of_nonneg_left hgm hBC]

/-- Pairwise concavity step for the norm. Jensen holds along an admissible segment. -/
theorem F_jensen (A B C x y u0 u1 t : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1)
    (hp0 : 0 ≤ 1 - u0 * x ^ 2) (hq0 : 0 ≤ 1 - u0 * y ^ 2)
    (hp1 : 0 ≤ 1 - u1 * x ^ 2) (hq1 : 0 ≤ 1 - u1 * y ^ 2) :
    t * F A B C x y u1 + (1 - t) * F A B C x y u0
      ≤ F A B C x y (t * u1 + (1 - t) * u0) := by
  unfold F
  calc t * Real.sqrt (Fsq A B C x y u1) + (1 - t) * Real.sqrt (Fsq A B C x y u0)
      ≤ Real.sqrt (t * Fsq A B C x y u1 + (1 - t) * Fsq A B C x y u0) :=
        sqrt_concave (Fsq_nonneg A B C x y u0 hB hC hu0 hp0 hq0)
          (Fsq_nonneg A B C x y u1 hB hC hu1 hp1 hq1) ht0 ht1
    _ ≤ Real.sqrt (Fsq A B C x y (t * u1 + (1 - t) * u0)) :=
        Real.sqrt_le_sqrt (Fsq_jensen A B C x y u0 u1 t hB hC ht0 ht1 hp0 hq0 hp1 hq1)

/-- Value at the starting point: `F 0 = B + C`. -/
theorem F_zero (A B C x y : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) : F A B C x y 0 = B + C := by
  unfold F Fsq
  have h1 : (1 - 0 * x ^ 2) * (1 - 0 * y ^ 2) = (1:ℝ) := by ring
  rw [h1, Real.sqrt_one]
  rw [show 0 * A ^ 2 + B ^ 2 * (1 - 0 * x ^ 2) + C ^ 2 * (1 - 0 * y ^ 2) + 2 * B * C * 1
      = (B + C) ^ 2 by ring]
  exact Real.sqrt_sq (by linarith)

/-- Endpoint comparison for one pair. Suppose `u* ≥ 1` is admissible. Then
`F 1 ≥ (1 - 1/u*) F 0 + F(u*)/u*`. -/
theorem F_comparison (A B C x y us : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hus : 1 ≤ us)
    (hp : 0 ≤ 1 - us * x ^ 2) (hq : 0 ≤ 1 - us * y ^ 2) :
    (1 - 1 / us) * F A B C x y 0 + (1 / us) * F A B C x y us ≤ F A B C x y 1 := by
  have hpos : 0 < us := by linarith
  have ht0 : 0 ≤ 1 / us := div_nonneg zero_le_one hpos.le
  have ht1 : 1 / us ≤ 1 := (div_le_one hpos).mpr hus
  have h := F_jensen A B C x y 0 us (1 / us) hB hC ht0 ht1 le_rfl hpos.le
    (by norm_num) (by norm_num) hp hq
  have e : 1 / us * us + (1 - 1 / us) * 0 = 1 := by
    rw [mul_zero, add_zero, one_div, inv_mul_cancel₀ hpos.ne']
  rw [e] at h
  linarith

/-- Comparison against a lower bound `m ≤ F(u*)` at the first contact parameter. -/
theorem F_comparison_bound (A B C x y us m : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hus : 1 ≤ us)
    (hp : 0 ≤ 1 - us * x ^ 2) (hq : 0 ≤ 1 - us * y ^ 2) (hm : m ≤ F A B C x y us) :
    (1 - 1 / us) * (B + C) + (1 / us) * m ≤ F A B C x y 1 := by
  have hpos : 0 < us := by linarith
  have ht0 : 0 ≤ 1 / us := div_nonneg zero_le_one hpos.le
  have h := F_comparison A B C x y us hB hC hus hp hq
  rw [F_zero A B C x y hB hC] at h
  have := mul_le_mul_of_nonneg_left hm ht0
  linarith

/-- Jensen for a finite sum `f(u) = ∑ F_i(u)` of pairwise norms along an admissible segment. -/
theorem sum_F_jensen {ι : Type*} (s : Finset ι) (A B C x y : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i) (u0 u1 t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1)
    (hp0 : ∀ i ∈ s, 0 ≤ 1 - u0 * x i ^ 2) (hq0 : ∀ i ∈ s, 0 ≤ 1 - u0 * y i ^ 2)
    (hp1 : ∀ i ∈ s, 0 ≤ 1 - u1 * x i ^ 2) (hq1 : ∀ i ∈ s, 0 ≤ 1 - u1 * y i ^ 2) :
    t * (∑ i ∈ s, F (A i) (B i) (C i) (x i) (y i) u1)
      + (1 - t) * (∑ i ∈ s, F (A i) (B i) (C i) (x i) (y i) u0)
      ≤ ∑ i ∈ s, F (A i) (B i) (C i) (x i) (y i) (t * u1 + (1 - t) * u0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i hi =>
    F_jensen (A i) (B i) (C i) (x i) (y i) u0 u1 t (hB i) (hC i) ht0 ht1 hu0 hu1
      (hp0 i hi) (hq0 i hi) (hp1 i hi) (hq1 i hi))

/-- Endpoint comparison for the finite sum:
`f(1) ≥ (1 - 1/u*) f(0) + f(u*)/u*`, where `f(0) = ∑ (B_i + C_i)`. -/
theorem sum_F_comparison {ι : Type*} (s : Finset ι) (A B C x y : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i) (us : ℝ) (hus : 1 ≤ us)
    (hp : ∀ i ∈ s, 0 ≤ 1 - us * x i ^ 2) (hq : ∀ i ∈ s, 0 ≤ 1 - us * y i ^ 2) :
    (1 - 1 / us) * (∑ i ∈ s, (B i + C i))
      + (1 / us) * (∑ i ∈ s, F (A i) (B i) (C i) (x i) (y i) us)
      ≤ ∑ i ∈ s, F (A i) (B i) (C i) (x i) (y i) 1 := by
  have hpos : 0 < us := by linarith
  have ht0 : 0 ≤ 1 / us := div_nonneg zero_le_one hpos.le
  have ht1 : 1 / us ≤ 1 := (div_le_one hpos).mpr hus
  have h := sum_F_jensen s A B C x y hB hC 0 us (1 / us) ht0 ht1 le_rfl hpos.le
    (fun i _ => by norm_num) (fun i _ => by norm_num) hp hq
  have e : 1 / us * us + (1 - 1 / us) * 0 = 1 := by
    rw [mul_zero, add_zero, one_div, inv_mul_cancel₀ hpos.ne']
  rw [e] at h
  have h0 : ∑ i ∈ s, F (A i) (B i) (C i) (x i) (y i) 0 = ∑ i ∈ s, (B i + C i) :=
    Finset.sum_congr rfl (fun i _ => F_zero (A i) (B i) (C i) (x i) (y i) (hB i) (hC i))
  rw [h0] at h
  linarith

-- Scope: concavity of the scalar geometric mean for nonnegative pairs and a convex weight.
#print axioms FiveConcavity.gm_concave
-- Scope: Jensen for the squared norm along any admissible segment (pairwise step).
#print axioms FiveConcavity.Fsq_jensen
-- Scope: Jensen for the norm F = √Fsq along any admissible segment, with B, C ≥ 0.
#print axioms FiveConcavity.F_jensen
-- Scope: comparison F 1 ≥ (1 - 1/u*) F 0 + F(u*)/u* for admissible u* ≥ 1.
#print axioms FiveConcavity.F_comparison
-- Scope: the same comparison for finite sums of pairwise norms, with f(0) = ∑ (B_i + C_i).
#print axioms FiveConcavity.sum_F_comparison

end FiveConcavity
