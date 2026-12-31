import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QGuessFixed

/-- `Δ(a) = (1-a) a² / (4 + 3a + √(16+24a))` from the manuscript. -/
noncomputable def Delta (a : ℝ) : ℝ :=
  (1 - a) * a ^ 2 / (4 + 3 * a + Real.sqrt (16 + 24 * a))

/-- Second branch of `g`: `(1-a)(1-h)((1+2a)h-1)/(2h(3+h))`. -/
noncomputable def s2 (a h : ℝ) : ℝ :=
  (1 - a) * (1 - h) * ((1 + 2 * a) * h - 1) / (2 * h * (3 + h))

/-- First branch of `g`, with `s = 1 - a²` and `G_a(h) = √(1-a²) - h`. -/
noncomputable def g1 (a h : ℝ) : ℝ :=
  ((1 - a ^ 2) * (1 - h) - (Real.sqrt (1 - a ^ 2) - h)) / (3 + h)

/-- Branch point `k_a = √((1-a)/(1+a))`. -/
noncomputable def kk (a : ℝ) : ℝ := Real.sqrt ((1 - a) / (1 + a))

lemma sqrt_facts (a : ℝ) (ha0 : 0 < a) :
    0 ≤ Real.sqrt (16 + 24 * a) ∧ (Real.sqrt (16 + 24 * a)) ^ 2 = 16 + 24 * a ∧
      4 < Real.sqrt (16 + 24 * a) ∧ Real.sqrt (16 + 24 * a) < 4 + 3 * a := by
  have h0 := Real.sqrt_nonneg (16 + 24 * a)
  have h1 : (Real.sqrt (16 + 24 * a)) ^ 2 = 16 + 24 * a := Real.sq_sqrt (by linarith)
  refine ⟨h0, h1, by nlinarith, by nlinarith [mul_pos ha0 ha0]⟩

/-- The exact gap identity: `Δ - s2 = (1-a)(3-(t-1)h)² / (18 h (3+h))`. -/
lemma gap_identity (a h t : ℝ) (ht : t ^ 2 = 16 + 24 * a) (hden : 4 + 3 * a + t ≠ 0)
    (hh : h ≠ 0) (h3 : 3 + h ≠ 0) :
    (1 - a) * a ^ 2 / (4 + 3 * a + t)
      - (1 - a) * (1 - h) * ((1 + 2 * a) * h - 1) / (2 * h * (3 + h))
      = (1 - a) * (3 - (t - 1) * h) ^ 2 / (18 * h * (3 + h)) := by
  have e1 : (1 - a) * a ^ 2 / (4 + 3 * a + t) = (1 - a) * (4 + 3 * a - t) / 9 := by
    rw [div_eq_div_iff hden (by norm_num)]
    linear_combination (1 - a) * ht
  have hd2 : (2 * h * (3 + h)) ≠ 0 := by
    have h2 : (2:ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero h2 hh) h3
  have hd18 : (18 * h * (3 + h)) ≠ 0 := by
    have h18 : (18:ℝ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero h18 hh) h3
  have h9 : (9:ℝ) ≠ 0 := by norm_num
  rw [e1, div_sub_div _ _ h9 hd2, div_eq_div_iff (mul_ne_zero h9 hd2) hd18]
  linear_combination (-(1 - a) * h ^ 2 * (18 * h * (3 + h))) * ht

-- Scope: for 0<a<1, h>0, the second branch s2 satisfies s2 ≤ Δ(a),
-- with equality iff h = 3/(√(16+24a) - 1).
theorem second_branch_max (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hh : 0 < h) :
    s2 a h ≤ Delta a ∧ (s2 a h = Delta a ↔ h = 3 / (Real.sqrt (16 + 24 * a) - 1)) := by
  obtain ⟨ht0, ht, ht4, ht5⟩ := sqrt_facts a ha0
  set t := Real.sqrt (16 + 24 * a) with htdef
  have hgap : Delta a - s2 a h = (1 - a) * (3 - (t - 1) * h) ^ 2 / (18 * h * (3 + h)) := by
    unfold Delta s2
    exact gap_identity a h t ht (by linarith : (0:ℝ) < 4 + 3 * a + t).ne' hh.ne'
      (by linarith : (0:ℝ) < 3 + h).ne'
  have hdpos : 0 < 18 * h * (3 + h) :=
    mul_pos (mul_pos (by norm_num : (0:ℝ) < 18) hh) (by linarith : (0:ℝ) < 3 + h)
  have hpos : 0 ≤ (1 - a) * (3 - (t - 1) * h) ^ 2 / (18 * h * (3 + h)) :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hdpos.le
  refine ⟨by linarith, ?_⟩
  have htne : t - 1 ≠ 0 := (by linarith : (0:ℝ) < t - 1).ne'
  constructor
  · intro heq
    have h0 : (1 - a) * (3 - (t - 1) * h) ^ 2 / (18 * h * (3 + h)) = 0 := by
      rw [← hgap]; linarith
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exfalso; linarith
      · have h3 : 3 - (t - 1) * h = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
        rw [eq_div_iff htne]
        linarith
    · exfalso; linarith
  · intro hh'
    have hm : (t - 1) * h = 3 := by
      rw [hh']; field_simp
    have h3 : 3 - (t - 1) * h = 0 := by linarith
    have hz : Delta a - s2 a h = 0 := by
      rw [hgap, h3]; norm_num
    linarith

-- Scope: the maximizing h = 3/(√(16+24a) - 1) lies in [k_a, 1) for 0<a<1.
theorem maximizer_in_range (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    kk a ≤ 3 / (Real.sqrt (16 + 24 * a) - 1) ∧ 3 / (Real.sqrt (16 + 24 * a) - 1) < 1 := by
  obtain ⟨ht0, ht, ht4, ht5⟩ := sqrt_facts a ha0
  set t := Real.sqrt (16 + 24 * a) with htdef
  have htm : 0 < t - 1 := by linarith
  have htne : t - 1 ≠ 0 := htm.ne'
  refine ⟨?_, (div_lt_one htm).mpr (by linarith)⟩
  have hq : 3 / (t - 1) * (t - 1) = 3 := by field_simp
  have hq0 : 0 ≤ 3 / (t - 1) := div_nonneg (by norm_num) htm.le
  have hle : (1 - a) / (1 + a) ≤ (3 / (t - 1)) ^ 2 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 + a)]
    have h1 : (t - 1) ^ 2 ≤ (3 + 3 * a) ^ 2 := by nlinarith
    have h2 : (1 - a) * (t - 1) ^ 2 ≤ (1 - a) * (3 + 3 * a) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (1 - a) * (3 + 3 * a) ^ 2 ≤ 9 * (1 + a) := by
      nlinarith [mul_nonneg (mul_nonneg ha0.le ha0.le) (by linarith : (0:ℝ) ≤ 1 + a)]
    have h4 : (t - 1) ^ 2 * ((3 / (t - 1)) ^ 2 * (1 + a)) = 9 * (1 + a) := by
      linear_combination (3 / (t - 1) * (t - 1) + 3) * (1 + a) * hq
    have hpos : 0 < (t - 1) ^ 2 := pow_pos htm 2
    nlinarith
  unfold kk
  calc Real.sqrt ((1 - a) / (1 + a)) ≤ Real.sqrt ((3 / (t - 1)) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 3 / (t - 1) := Real.sqrt_sq hq0

-- Scope: first branch g(h) = ((1-a²)(1-h) - (√(1-a²) - h))/(3+h) satisfies g(h) ≤ Δ(a)
-- for 0 ≤ h ≤ k_a (via monotonicity on [0,k_a] and continuity g1(k_a) = s2(k_a)).
theorem first_branch_le (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (h0 : 0 ≤ h)
    (hk : h ≤ kk a) : g1 a h ≤ Delta a := by
  set k := kk a with hkdef
  have hfrac : 0 < (1 - a) / (1 + a) := div_pos (by linarith) (by linarith)
  have hkpos : 0 < k := Real.sqrt_pos.mpr hfrac
  have hk2 : k ^ 2 = (1 - a) / (1 + a) := Real.sq_sqrt hfrac.le
  have e : (1 - a) / (1 + a) * (1 + a) = 1 - a :=
    div_mul_cancel₀ _ (by linarith : (0:ℝ) < 1 + a).ne'
  have hk3 : k ^ 2 * (1 + a) = 1 - a := by rw [hk2]; exact e
  have hcs : (k * (1 + a)) ^ 2 = 1 - a ^ 2 := by linear_combination (1 + a) * hk3
  have hc : Real.sqrt (1 - a ^ 2) = k * (1 + a) := by
    rw [← hcs]
    exact Real.sqrt_sq (mul_nonneg hkpos.le (by linarith))
  have hc1 : k * (1 + a) ≤ 1 := by
    nlinarith [hcs, mul_pos hkpos (by linarith : (0:ℝ) < 1 + a), sq_nonneg a]
  have hB : 0 ≤ 3 * a ^ 2 - (1 - a ^ 2 - k * (1 + a)) := by
    nlinarith [mul_nonneg (mul_nonneg hkpos.le (by linarith : (0:ℝ) ≤ 1 + a))
      (by linarith : (0:ℝ) ≤ 1 - k * (1 + a)), hcs, sq_nonneg a]
  have hne1 : (3 + k) ≠ 0 := (by linarith : (0:ℝ) < 3 + k).ne'
  have hne2 : (3 + h) ≠ 0 := (by linarith : (0:ℝ) < 3 + h).ne'
  have hgk : g1 a k = s2 a k := by
    unfold g1 s2
    rw [hc, div_eq_div_iff hne1 (mul_ne_zero (mul_ne_zero (by norm_num) hkpos.ne') hne1)]
    linear_combination (-(3 + k)) * hk3
  have hmono : g1 a h ≤ g1 a k := by
    unfold g1
    rw [hc]
    have key : ((1 - a ^ 2) * (1 - k) - (k * (1 + a) - k)) / (3 + k)
        - ((1 - a ^ 2) * (1 - h) - (k * (1 + a) - h)) / (3 + h)
        = (k - h) * (3 * a ^ 2 - (1 - a ^ 2 - k * (1 + a))) / ((3 + k) * (3 + h)) := by
      rw [div_sub_div _ _ hne1 hne2]
      congr 1
      ring
    have hnn : 0 ≤ (k - h) * (3 * a ^ 2 - (1 - a ^ 2 - k * (1 + a))) / ((3 + k) * (3 + h)) :=
      div_nonneg (mul_nonneg (by linarith) hB)
        (mul_pos (by linarith : (0:ℝ) < 3 + k) (by linarith : (0:ℝ) < 3 + h)).le
    linarith [key, hnn]
  calc g1 a h ≤ g1 a k := hmono
    _ = s2 a k := hgk
    _ ≤ Delta a := (second_branch_max a k ha0 ha1 hkpos).1

end QGuessFixed

#print axioms QGuessFixed.second_branch_max
#print axioms QGuessFixed.maximizer_in_range
#print axioms QGuessFixed.first_branch_le
