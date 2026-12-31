import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CurvedModulus

open Finset

/-- Weighted power mean inequality for sub-probability weights (∑ w ≤ 1),
allowing vanishing weights and distances, real exponents 0 < p ≤ q. -/
theorem weighted_power_mean_le {ι : Type*} (S : Finset ι) (w D : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hD : ∀ i ∈ S, 0 ≤ D i) (hW : ∑ i ∈ S, w i ≤ 1)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∑ i ∈ S, w i * D i ^ p ≤ (∑ i ∈ S, w i * D i ^ q) ^ (p / q) := by
  have hS2 : 0 ≤ ∑ i ∈ S, w i * D i ^ q :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hD i hi) _))
  have hS1 : 0 ≤ ∑ i ∈ S, w i * D i ^ p :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hD i hi) _))
  have hW0 : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW0 with h0 | hWpos
  · have hz : ∀ i ∈ S, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp h0.symm
    have : ∑ i ∈ S, w i * D i ^ p = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])
    rw [this]; exact Real.rpow_nonneg hS2 _
  · set W := ∑ i ∈ S, w i with hWdef
    set a := q / p with ha
    have ha1 : 1 ≤ a := by rw [ha, le_div_iff₀ hp]; linarith
    have hone : ∑ i ∈ S, w i / W = 1 := by
      calc ∑ i ∈ S, w i / W = (∑ i ∈ S, w i) * W⁻¹ := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
        _ = 1 := mul_inv_cancel₀ hWpos.ne'
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow S (fun i => w i / W)
      (fun i => D i ^ p)
      (fun i hi => div_nonneg (hw i hi) hWpos.le)
      hone
      (fun i hi => Real.rpow_nonneg (hD i hi) _) ha1
    have hmean' : (∑ i ∈ S, w i / W * D i ^ p) ^ a
        ≤ ∑ i ∈ S, w i / W * (D i ^ p) ^ a := hmean
    have hpow : ∀ i ∈ S, (D i ^ p) ^ a = D i ^ q := by
      intro i hi
      rw [← Real.rpow_mul (hD i hi)]
      congr 1
      rw [ha]; field_simp
    have hL : ∑ i ∈ S, w i / W * D i ^ p = (∑ i ∈ S, w i * D i ^ p) / W := by
      rw [div_eq_mul_inv (∑ i ∈ S, w i * D i ^ p) W, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    have hR : ∑ i ∈ S, w i / W * (D i ^ p) ^ a = (∑ i ∈ S, w i * D i ^ q) / W := by
      rw [div_eq_mul_inv (∑ i ∈ S, w i * D i ^ q) W, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i hi; rw [hpow i hi]; ring
    rw [hL, hR, Real.div_rpow hS1 hWpos.le] at hmean'
    have hWa : 0 < W ^ a := Real.rpow_pos_of_pos hWpos a
    have h1 : (∑ i ∈ S, w i * D i ^ p) ^ a ≤ (∑ i ∈ S, w i * D i ^ q) / W * W ^ a :=
      (div_le_iff₀ hWa).mp hmean'
    have h2 : W ^ a / W ≤ 1 := by
      rw [← Real.rpow_sub_one hWpos.ne']
      exact Real.rpow_le_one hWpos.le hW (by linarith)
    have h4 : (∑ i ∈ S, w i * D i ^ p) ^ a ≤ ∑ i ∈ S, w i * D i ^ q := by
      calc (∑ i ∈ S, w i * D i ^ p) ^ a ≤ (∑ i ∈ S, w i * D i ^ q) / W * W ^ a := h1
        _ = W ^ a / W * (∑ i ∈ S, w i * D i ^ q) := by ring
        _ ≤ 1 * (∑ i ∈ S, w i * D i ^ q) := mul_le_mul_of_nonneg_right h2 hS2
        _ = ∑ i ∈ S, w i * D i ^ q := one_mul _
    have ha0 : a ≠ 0 := (by linarith : (0:ℝ) < a).ne'
    calc ∑ i ∈ S, w i * D i ^ p
        = ((∑ i ∈ S, w i * D i ^ p) ^ a) ^ a⁻¹ := (Real.rpow_rpow_inv hS1 ha0).symm
      _ ≤ (∑ i ∈ S, w i * D i ^ q) ^ a⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hS1 _) h4 (inv_nonneg.mpr (by linarith))
      _ = (∑ i ∈ S, w i * D i ^ q) ^ (p / q) := by rw [ha, inv_div]

/-- Scope: the quantitative step of Proposition `quantitative` (curved.tex).
From the midpoint estimate `2c ∑ w D^q ≤ 1 - s²` and the testing estimate
`t ≥ ∑ w (1 - C² D^p / 2)` (both taken as hypotheses, as in the manuscript),
we prove (1) the displayed bound `t ≥ s² - ½ C² ((1-s²)/(2c))^(p/q)`,
(2) positivity of `c' = ½ (1 + (C²/2)(1/(2c))^(p/q))^(-q/p)`, and
(3) `s ≤ 1 - c' (1-t)^(q/p)`. The constant `c'` depends only on p, q, c, C
(not on the index family / dimension). Weights and distances may vanish. -/
theorem curved_modulus_bound {ι : Type*} (S : Finset ι) (w D : ι → ℝ)
    (s t p q c C : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hD : ∀ i ∈ S, 0 ≤ D i)
    (hsW : s ^ 2 ≤ ∑ i ∈ S, w i) (hW1 : ∑ i ∈ S, w i ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (_ht0 : 0 ≤ t) (ht1 : t < 1)
    (hp : 0 < p) (hpq : p ≤ q) (hc : 0 < c) (_hC : 0 ≤ C)
    (hmid : 2 * c * ∑ i ∈ S, w i * D i ^ q ≤ 1 - s ^ 2)
    (htest : ∑ i ∈ S, w i * (1 - C ^ 2 * D i ^ p / 2) ≤ t) :
    s ^ 2 - (1 / 2) * C ^ 2 * ((1 - s ^ 2) / (2 * c)) ^ (p / q) ≤ t ∧
    0 < (1 / 2) * (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ (p / q)) ^ (-(q / p)) ∧
    s ≤ 1 - (1 / 2) * (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ (p / q)) ^ (-(q / p))
          * (1 - t) ^ (q / p) := by
  have hq : 0 < q := by linarith
  have hp' : p ≠ 0 := hp.ne'
  have hq' : q ≠ 0 := hq.ne'
  have hra : p / q * (q / p) = 1 := by
    rw [div_mul_div_comm, mul_comm p q]; exact div_self (mul_ne_zero hq' hp')
  have hr0 : 0 ≤ p / q := div_nonneg hp.le hq.le
  have hr1 : p / q ≤ 1 := by rw [div_le_one hq]; exact hpq
  have ha0 : 0 ≤ q / p := div_nonneg hq.le hp.le
  have hS1 := weighted_power_mean_le S w D hw hD hW1 hp hpq
  set r := p / q with hr
  set a := q / p with ha
  have hS2 : 0 ≤ ∑ i ∈ S, w i * D i ^ q :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hD i hi) _))
  have hS2A : ∑ i ∈ S, w i * D i ^ q ≤ (1 - s ^ 2) / (2 * c) := by
    rw [le_div_iff₀ (by linarith), mul_comm (∑ i ∈ S, w i * D i ^ q) (2 * c)]
    exact hmid
  have hS1A : ∑ i ∈ S, w i * D i ^ p ≤ ((1 - s ^ 2) / (2 * c)) ^ r :=
    le_trans hS1 (Real.rpow_le_rpow hS2 hS2A hr0)
  have hsplit : ∑ i ∈ S, w i * (1 - C ^ 2 * D i ^ p / 2)
      = ∑ i ∈ S, w i - C ^ 2 / 2 * ∑ i ∈ S, w i * D i ^ p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hC2 : 0 ≤ C ^ 2 / 2 := by have := sq_nonneg C; linarith
  have hmul := mul_le_mul_of_nonneg_left hS1A hC2
  have hdisp : s ^ 2 - (1 / 2) * C ^ 2 * ((1 - s ^ 2) / (2 * c)) ^ r ≤ t := by
    have e : (1 / 2) * C ^ 2 * ((1 - s ^ 2) / (2 * c)) ^ r
        = C ^ 2 / 2 * ((1 - s ^ 2) / (2 * c)) ^ r := by ring
    rw [hsplit] at htest
    linarith [e, hmul, htest, hsW]
  have hB0 : 0 ≤ (1 / (2 * c)) ^ r :=
    Real.rpow_nonneg (div_nonneg zero_le_one (by linarith)) _
  have hK0 : 0 ≤ (C ^ 2 / 2) * (1 / (2 * c)) ^ r := mul_nonneg hC2 hB0
  have hKpos : 0 < 1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r := by linarith
  refine ⟨hdisp, ?_, ?_⟩
  · exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hKpos _)
  · have hx0 : 0 < 1 - s ^ 2 := by nlinarith
    have hx1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have hAsplit : ((1 - s ^ 2) / (2 * c)) ^ r
        = (1 - s ^ 2) ^ r * (1 / (2 * c)) ^ r := by
      rw [div_eq_mul_one_div (1 - s ^ 2) (2 * c),
        Real.mul_rpow hx0.le (div_nonneg zero_le_one (by linarith))]
    have hxr : 1 - s ^ 2 ≤ (1 - s ^ 2) ^ r := by
      have h1 : (1 - s ^ 2) ^ r * (1 - s ^ 2) ^ (1 - r) = 1 - s ^ 2 := by
        rw [← Real.rpow_add hx0]
        have : r + (1 - r) = 1 := by ring
        rw [this, Real.rpow_one]
      have h2 : (1 - s ^ 2) ^ (1 - r) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by linarith)
      have h3 : 0 ≤ (1 - s ^ 2) ^ r := Real.rpow_nonneg hx0.le r
      calc 1 - s ^ 2 = (1 - s ^ 2) ^ r * (1 - s ^ 2) ^ (1 - r) := h1.symm
        _ ≤ (1 - s ^ 2) ^ r * 1 := mul_le_mul_of_nonneg_left h2 h3
        _ = (1 - s ^ 2) ^ r := mul_one _
    have h1t : 1 - t ≤ (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) * (1 - s ^ 2) ^ r := by
      rw [hAsplit] at hdisp
      have e : (1 / 2) * C ^ 2 * ((1 - s ^ 2) ^ r * (1 / (2 * c)) ^ r)
          = (C ^ 2 / 2) * (1 / (2 * c)) ^ r * (1 - s ^ 2) ^ r := by ring
      have e2 : (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) * (1 - s ^ 2) ^ r
          = (1 - s ^ 2) ^ r + (C ^ 2 / 2) * (1 / (2 * c)) ^ r * (1 - s ^ 2) ^ r := by ring
      linarith [e, e2, hxr, hdisp]
    have hx2u : 1 - s ^ 2 ≤ 2 * (1 - s) := by nlinarith [sq_nonneg (1 - s)]
    have hxr2 : (1 - s ^ 2) ^ r ≤ (2 * (1 - s)) ^ r := Real.rpow_le_rpow hx0.le hx2u hr0
    have h1t' : 1 - t ≤ (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) * (2 * (1 - s)) ^ r :=
      le_trans h1t (mul_le_mul_of_nonneg_left hxr2 hKpos.le)
    have hpowa : (1 - t) ^ a
        ≤ ((1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) * (2 * (1 - s)) ^ r) ^ a :=
      Real.rpow_le_rpow (by linarith) h1t' ha0
    have heq : ((1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) * (2 * (1 - s)) ^ r) ^ a
        = (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a * (2 * (1 - s)) := by
      rw [Real.mul_rpow hKpos.le (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith), hra, Real.rpow_one]
    have hKa : 0 < (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a :=
      Real.rpow_pos_of_pos hKpos a
    have hneg : (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ (-a)
        = ((1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a)⁻¹ := Real.rpow_neg hKpos.le a
    have hinv : ((1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a)⁻¹
        * (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a = 1 := inv_mul_cancel₀ hKa.ne'
    have hmain : (1 / 2) * (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ (-a) * (1 - t) ^ a
        ≤ 1 - s := by
      rw [hneg]
      calc (1 / 2) * ((1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a)⁻¹ * (1 - t) ^ a
          ≤ (1 / 2) * ((1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a)⁻¹
              * ((1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a * (2 * (1 - s))) :=
            mul_le_mul_of_nonneg_left (le_trans hpowa heq.le)
              (mul_nonneg (by norm_num) (inv_nonneg.mpr hKa.le))
        _ = (1 / 2) * (((1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a)⁻¹
              * (1 + (C ^ 2 / 2) * (1 / (2 * c)) ^ r) ^ a) * (2 * (1 - s)) := by ring
        _ = 1 - s := by rw [hinv]; ring
    linarith

end CurvedModulus

#print axioms CurvedModulus.weighted_power_mean_le
#print axioms CurvedModulus.curved_modulus_bound
