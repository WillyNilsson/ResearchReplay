import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QGameCore
import QBiasDecomposition

namespace QGameSplit

open QGameCore

variable {I : Type} [Fintype I]

/-- r_i = (P_i + Q_i)/2 -/
noncomputable def half (P Q : I → ℝ) (i : I) : ℝ := (P i + Q i) / 2

/-- b_i = (P_i - Q_i)/(P_i + Q_i), with 0/0 = 0 -/
noncomputable def bias (P Q : I → ℝ) (i : I) : ℝ := (P i - Q i) / (P i + Q i)

/-- |H_i| / r_i, with x/0 = 0 -/
noncomputable def ovl (P Q H : I → ℝ) (i : I) : ℝ := |H i| / half P Q i

lemma sum_div_univ (f : I → ℝ) (c : ℝ) : ∑ i, f i / c = (∑ i, f i) / c := by
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]

lemma rb_eq (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p + q) / 2 * ((p - q) / (p + q)) = (p - q) / 2 := by
  by_cases h : p + q = 0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    rw [hp0, hq0]; norm_num
  · calc (p + q) / 2 * ((p - q) / (p + q)) = (p - q) / 2 * ((p + q) / (p + q)) := by ring
      _ = (p - q) / 2 := by rw [div_self h, mul_one]

lemma half_mul_ovl (p q h : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : h ^ 2 ≤ p * q) :
    (p + q) / 2 * (|h| / ((p + q) / 2)) = |h| := by
  by_cases hs : p + q = 0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    have hsq : h ^ 2 = 0 :=
      le_antisymm (by rw [hp0, hq0] at hh; linarith) (sq_nonneg h)
    have hz : h = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
    rw [hs, zero_div, zero_mul, hz, abs_zero]
  · have hne : (p + q) / 2 ≠ 0 := by
      intro e; apply hs; linarith
    calc (p + q) / 2 * (|h| / ((p + q) / 2)) = |h| * ((p + q) / 2 / ((p + q) / 2)) := by ring
      _ = |h| := by rw [div_self hne, mul_one]

lemma comp_pos (n p q h : ℝ) (hn : 0 ≤ n) (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : h ^ 2 ≤ p * q) :
    Pos (n * (1 + (p - q) / (p + q))) (n * (1 - (p - q) / (p + q)))
      (n * (|h| / ((p + q) / 2))) := by
  by_cases hs : p + q = 0
  · have hb0 : (p - q) / (p + q) = 0 := by rw [hs, div_zero]
    have hc0 : |h| / ((p + q) / 2) = 0 := by rw [hs, zero_div, div_zero]
    rw [hb0, hc0]
    unfold Pos
    simp only [add_zero, sub_zero, mul_one, mul_zero]
    exact ⟨hn, hn, by nlinarith [mul_nonneg hn hn]⟩
  · have hspos : 0 < p + q := lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hs)
    obtain ⟨b, hb⟩ : ∃ b, b = (p - q) / (p + q) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (p + q) / 2 := ⟨_, rfl⟩
    rw [← hb, ← hr]
    have hrpos : 0 < r := by rw [hr]; linarith
    have hbs : b * (p + q) = p - q := by
      rw [hb]
      calc (p - q) / (p + q) * (p + q) = (p - q) * ((p + q) / (p + q)) := by ring
        _ = p - q := by rw [div_self hs, mul_one]
    have hrb : r * b = (p - q) / 2 := by rw [hr, hb]; exact rb_eq p q hp hq
    have h1 : 0 ≤ 1 + b := by
      by_contra hc
      have hc' : 1 + b < 0 := not_le.mp hc
      have := mul_neg_of_neg_of_pos hc' hspos
      nlinarith
    have h2 : 0 ≤ 1 - b := by
      by_contra hc
      have hc' : 1 - b < 0 := not_le.mp hc
      have := mul_neg_of_neg_of_pos hc' hspos
      nlinarith
    obtain ⟨c, hc⟩ : ∃ c, c = |h| / r := ⟨_, rfl⟩
    rw [← hc]
    have hcr : c * r = |h| := by
      rw [hc]
      calc |h| / r * r = |h| * (r / r) := by ring
        _ = |h| := by rw [div_self (ne_of_gt hrpos), mul_one]
    have e1 : c ^ 2 * r ^ 2 = h ^ 2 := by rw [← mul_pow, hcr, sq_abs]
    have e2 : (1 - b ^ 2) * r ^ 2 = p * q := by
      have : (1 - b ^ 2) * r ^ 2 = r ^ 2 - (r * b) ^ 2 := by ring
      rw [this, hrb, hr]; ring
    have key : c ^ 2 * r ^ 2 ≤ (1 - b ^ 2) * r ^ 2 := by rw [e1, e2]; exact hh
    have hc2 : c ^ 2 ≤ 1 - b ^ 2 := le_of_mul_le_mul_right key (pow_pos hrpos 2)
    unfold Pos
    refine ⟨mul_nonneg hn h1, mul_nonneg hn h2, ?_⟩
    have := mul_le_mul_of_nonneg_left hc2 (sq_nonneg n)
    calc (n * c) ^ 2 = n ^ 2 * c ^ 2 := by ring
      _ ≤ n ^ 2 * (1 - b ^ 2) := this
      _ = n * (1 + b) * (n * (1 - b)) := by ring

-- Scope: exact decomposition of an arbitrary Gram decoder law `Law v P Q H` into a
-- convex combination (weights m on I × I) of two-label laws (supported on {k.1, k.2}),
-- each positive component a genuine law with overlap w k ∈ [0,1], mean overlap ≥ v,
-- and every linear payoff `score f g` preserved exactly.
theorem gram_split {v : ℝ} {P Q H : I → ℝ} (hL : Law v P Q H) :
    ∃ (m : I × I → ℝ) (X Y B : I × I → I → ℝ) (w : I × I → ℝ),
      (∀ k, 0 ≤ m k) ∧ (∑ k, m k = 1) ∧
      (∀ k, 0 < m k → Law (w k) (X k) (Y k) (B k)) ∧
      (∀ k i, i ≠ k.1 → i ≠ k.2 → X k i = 0 ∧ Y k i = 0) ∧
      (∀ k, 0 ≤ w k ∧ w k ≤ 1) ∧
      v ≤ ∑ k, m k * w k ∧
      (∀ f g : I → ℝ, score f g P Q = ∑ k, m k * score f g (X k) (Y k)) := by
  classical
  obtain ⟨hpos, hP, hQ, hH⟩ := hL
  have hp : ∀ i, 0 ≤ P i := by intro i; obtain ⟨a, _, _⟩ := hpos i; exact a
  have hq : ∀ i, 0 ≤ Q i := by intro i; obtain ⟨_, a, _⟩ := hpos i; exact a
  have hh : ∀ i, H i ^ 2 ≤ P i * Q i := by intro i; obtain ⟨_, _, a⟩ := hpos i; exact a
  have hr0 : ∀ i, 0 ≤ half P Q i := fun i => by unfold half; linarith [hp i, hq i]
  have hrs : ∑ i, half P Q i = 1 := by
    unfold half
    rw [sum_div_univ, Finset.sum_add_distrib, hP, hQ]; norm_num
  have hrbi : ∀ i, half P Q i * bias P Q i = (P i - Q i) / 2 :=
    fun i => rb_eq _ _ (hp i) (hq i)
  have hrb : ∑ i, half P Q i * bias P Q i = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hrbi i), sum_div_univ,
      Finset.sum_sub_distrib, hP, hQ]
    norm_num
  obtain ⟨mw, n, hmw0, hmw1, hn0, hn1, hnb, hns, _, _, hfun⟩ :=
    QBiasDecomposition.unbiased_split (half P Q) (bias P Q) hr0 hrs hrb
  have hc0 : ∀ i, 0 ≤ ovl P Q H i := fun i => div_nonneg (abs_nonneg _) (hr0 i)
  have hlaw : ∀ k, mw k ≠ 0 → Law (∑ i, n k i * ovl P Q H i)
      (fun i => n k i * (1 + bias P Q i)) (fun i => n k i * (1 - bias P Q i))
      (fun i => n k i * ovl P Q H i) := by
    intro k hk
    unfold Law
    refine ⟨fun i => comp_pos (n k i) (P i) (Q i) (H i) (hn0 k i) (hp i) (hq i) (hh i),
      ?_, ?_, rfl⟩
    · show ∑ i, n k i * (1 + bias P Q i) = 1
      have : ∑ i, n k i * (1 + bias P Q i) = ∑ i, n k i + ∑ i, n k i * bias P Q i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hn1 k hk, hnb k]; norm_num
    · show ∑ i, n k i * (1 - bias P Q i) = 1
      have : ∑ i, n k i * (1 - bias P Q i) = ∑ i, n k i - ∑ i, n k i * bias P Q i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hn1 k hk, hnb k]; norm_num
  refine ⟨mw, fun k i => n k i * (1 + bias P Q i), fun k i => n k i * (1 - bias P Q i),
    fun k i => n k i * ovl P Q H i,
    fun k => if mw k = 0 then 0 else ∑ i, n k i * ovl P Q H i,
    hmw0, hmw1, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    show Law (if mw k = 0 then 0 else ∑ i, n k i * ovl P Q H i)
      (fun i => n k i * (1 + bias P Q i)) (fun i => n k i * (1 - bias P Q i))
      (fun i => n k i * ovl P Q H i)
    rw [if_neg (ne_of_gt hk)]
    exact hlaw k (ne_of_gt hk)
  · intro k i h1 h2
    have hz : n k i = 0 := by
      by_contra hne
      rcases hns k i hne with e | e
      · exact h1 e
      · exact h2 e
    constructor
    · show n k i * (1 + bias P Q i) = 0
      rw [hz, zero_mul]
    · show n k i * (1 - bias P Q i) = 0
      rw [hz, zero_mul]
  · intro k
    show 0 ≤ (if mw k = 0 then (0:ℝ) else ∑ i, n k i * ovl P Q H i) ∧
      (if mw k = 0 then (0:ℝ) else ∑ i, n k i * ovl P Q H i) ≤ 1
    by_cases hk : mw k = 0
    · rw [if_pos hk]; norm_num
    · rw [if_neg hk]
      have habs := law_abs_le (hlaw k hk)
      exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hn0 k i) (hc0 i)),
        (abs_le.mp habs).2⟩
  · show v ≤ ∑ k, mw k * (if mw k = 0 then (0:ℝ) else ∑ i, n k i * ovl P Q H i)
    have e1 : ∑ k, mw k * (if mw k = 0 then (0:ℝ) else ∑ i, n k i * ovl P Q H i)
        = ∑ k, mw k * ∑ i, n k i * ovl P Q H i := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : mw k = 0
      · rw [hk]; ring
      · rw [if_neg hk]
    rw [e1, hfun (ovl P Q H)]
    have e2 : ∀ i, half P Q i * ovl P Q H i = |H i| :=
      fun i => half_mul_ovl (P i) (Q i) (H i) (hp i) (hq i) (hh i)
    rw [Finset.sum_congr rfl (fun i _ => e2 i), ← hH]
    exact Finset.sum_le_sum (fun i _ => le_abs_self (H i))
  · intro f g
    have hsc : ∀ k, score f g (fun i => n k i * (1 + bias P Q i))
        (fun i => n k i * (1 - bias P Q i))
        = ∑ i, n k i * (f i * (1 + bias P Q i) + g i * (1 - bias P Q i)) := by
      intro k
      show ∑ i, (f i * (n k i * (1 + bias P Q i)) + g i * (n k i * (1 - bias P Q i))) = _
      exact Finset.sum_congr rfl (fun i _ => by ring)
    show score f g P Q = ∑ k, mw k * score f g (fun i => n k i * (1 + bias P Q i))
        (fun i => n k i * (1 - bias P Q i))
    calc score f g P Q
        = ∑ i, half P Q i * (f i * (1 + bias P Q i) + g i * (1 - bias P Q i)) := by
          unfold score
          apply Finset.sum_congr rfl
          intro i _
          have e := rb_eq (P i) (Q i) (hp i) (hq i)
          show f i * P i + g i * Q i = (P i + Q i) / 2 *
            (f i * (1 + (P i - Q i) / (P i + Q i)) + g i * (1 - (P i - Q i) / (P i + Q i)))
          linear_combination (g i - f i) * e
      _ = ∑ k, mw k * ∑ i, n k i * (f i * (1 + bias P Q i) + g i * (1 - bias P Q i)) :=
          (hfun (fun i => f i * (1 + bias P Q i) + g i * (1 - bias P Q i))).symm
      _ = ∑ k, mw k * score f g (fun i => n k i * (1 + bias P Q i))
          (fun i => n k i * (1 - bias P Q i)) :=
          Finset.sum_congr rfl (fun k _ => by rw [hsc k])

end QGameSplit

#print axioms QGameSplit.gram_split
