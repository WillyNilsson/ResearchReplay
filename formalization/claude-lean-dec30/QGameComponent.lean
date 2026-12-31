import QGameCore
import QGameMix
import QHelstrom
import QGamePairScore
import QSourceSplit
import QMeanOverlap
import QGameSource
import QGuessFixed
import QGuessComplete
import QPriceComponents
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QGameComponent

open QGameCore

/-- Reconciling the two conventions for `G_a`: `QSourceSplit.G` uses `h ≤ k_a`
for the first branch, `QPriceComponents.Ga` uses `h < k_a`; at `h = k_a` both
formulas agree (`QSourceSplit.G_eq_at_k`). -/
theorem G_eq_Ga (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    QSourceSplit.G a h = QPriceComponents.Ga a h := by
  have hk : QSourceSplit.k a = QGuessFixed.kk a := rfl
  unfold QSourceSplit.G QPriceComponents.Ga
  rw [hk]
  by_cases h1 : h < QGuessFixed.kk a
  · rw [if_pos h1.le, if_pos h1]
  · by_cases h2 : h ≤ QGuessFixed.kk a
    · have he : h = QGuessFixed.kk a := le_antisymm h2 (not_lt.mp h1)
      rw [if_pos h2, if_neg h1, he, ← hk]
      exact QSourceSplit.G_eq_at_k ha0 ha1
    · rw [if_neg h2, if_neg h1]

-- Scope: per-component upper bound with an actual law. For f, g ≥ 0 with total mass 1,
-- q = f k + g k maximal, any law (w ∈ [0,1]) whose marginals are supported on {i, j},
-- 0 < a < 1 and s = 1 - a², the source overlap sqrt(1 - s + s w²) realizes
-- s * score + (1-s) * q - Δ(a). No inequality is assumed; all cases are proved.
theorem component_upper {I : Type} [Fintype I] [DecidableEq I] (f g : I → ℝ)
    (hf : ∀ m, 0 ≤ f m) (hg : ∀ m, 0 ≤ g m) (hsum : ∑ m, (f m + g m) = 1)
    (k : I) (hmax : ∀ m, f m + g m ≤ f k + g k) (i j : I)
    {w a s : ℝ} {P Q H : I → ℝ} (hL : Law w P Q H)
    (hsupp : ∀ m, m ≠ i → m ≠ j → P m = 0 ∧ Q m = 0)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha0 : 0 < a) (ha1 : a < 1) (hs : s = 1 - a ^ 2) :
    play (Real.sqrt (1 - s + s * w ^ 2)) f g
      (s * score f g P Q + (1 - s) * (f k + g k) - QGuessFixed.Delta a) := by
  have hDel := QGuessComplete.Delta_pos a ha0 ha1
  have hs0 : 0 ≤ s := by rw [hs]; nlinarith
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith [sq_nonneg a]
  have hw2 : w ^ 2 ≤ 1 := by nlinarith
  have harg1 : 1 - s + s * w ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hw2 hs0]
  have hx0 : 0 ≤ Real.sqrt (1 - s + s * w ^ 2) := Real.sqrt_nonneg _
  have hx1 : Real.sqrt (1 - s + s * w ^ 2) ≤ 1 := by
    have := Real.sqrt_le_sqrt harg1
    rwa [Real.sqrt_one] at this
  have hxabs : |Real.sqrt (1 - s + s * w ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg hx0]; exact hx1
  have hwabs : |w| ≤ 1 := by rw [abs_of_nonneg hw0]; exact hw1
  have fallback : score f g P Q ≤ f k + g k →
      play (Real.sqrt (1 - s + s * w ^ 2)) f g
        (s * score f g P Q + (1 - s) * (f k + g k) - QGuessFixed.Delta a) := by
    intro hsc
    have hm := mul_le_mul_of_nonneg_left hsc hs0
    exact play_mono (play_const _ f g k hxabs) (le_refl _) (by linarith)
  by_cases hij : i = j
  · have hsupp' : ∀ m, m ≠ i → P m = 0 ∧ Q m = 0 := fun m hm =>
      hsupp m hm (by rw [← hij]; exact hm)
    obtain ⟨-, -, -, -, hsc⟩ := QGameMix.law_single_support f g i hL hsupp'
    exact fallback (by rw [hsc]; exact hmax i)
  · have hscore := QGamePairScore.score_le_pair f g i j hij hL hsupp
    obtain ⟨_, _, hpd, hor⟩ := QGamePairScore.prior_bounds f g i j k hij hf hg hsum hmax
    have hd0 := QGamePairScore.dg_nonneg f g i j
    by_cases hsq : score f g P Q ≤ f k + g k
    · exact fallback hsq
    have hgt : f k + g k < score f g P Q := not_le.mp hsq
    by_cases hDd : QGamePairScore.DD f g i j w ≤ QGamePairScore.dg f g i j
    · rw [max_eq_left hDd] at hscore
      exact fallback (by linarith)
    have hdD : QGamePairScore.dg f g i j < QGamePairScore.DD f g i j w := not_le.mp hDd
    rw [max_eq_right hdD.le] at hscore
    have hm := mul_le_mul_of_nonneg_left hscore hs0
    have hD0 : 0 ≤ QGamePairScore.DD f g i j w := by
      unfold QGamePairScore.DD QHelstrom.dd; exact Real.sqrt_nonneg _
    -- Case q = p + d: the pair guesses at the source overlap suffice.
    have pairCase : f k + g k = QGamePairScore.pr f g i j + QGamePairScore.dg f g i j →
        play (Real.sqrt (1 - s + s * w ^ 2)) f g
          (s * score f g P Q + (1 - s) * (f k + g k) - QGuessFixed.Delta a) := by
      intro hq
      have hdz := QGameSource.dd_z (f i - f j) (g i - g j) w a
        (QGamePairScore.DD f g i j w) (QGamePairScore.dg f g i j)
        hw0 hw1 ha0.le ha1.le rfl rfl
      have hxeq : (1 - s + s * w ^ 2) = w ^ 2 + (1 - w ^ 2) * a ^ 2 := by rw [hs]; ring
      have hDx : QGamePairScore.DD f g i j (Real.sqrt (1 - s + s * w ^ 2))
          = Real.sqrt (s * (QGamePairScore.DD f g i j w) ^ 2
              + (1 - s) * (QGamePairScore.dg f g i j) ^ 2) := by
        show QHelstrom.dd (f i - f j) (g i - g j) (Real.sqrt (1 - s + s * w ^ 2)) = _
        rw [hxeq, hdz.2, hs]
        congr 1
        ring
      have hpair := QGamePairScore.play_pair f g i j hxabs
      rw [hDx] at hpair
      have hpay := QMeanOverlap.sqrt_payoff hs0 hs1 hD0 hd0
      have hmx := le_max_right (QGamePairScore.dg f g i j)
        (Real.sqrt (s * (QGamePairScore.DD f g i j w) ^ 2
              + (1 - s) * (QGamePairScore.dg f g i j) ^ 2))
      have hq' : s * (f k + g k)
          = s * (QGamePairScore.pr f g i j + QGamePairScore.dg f g i j) := by rw [hq]
      exact play_mono hpair (le_refl _) (by linarith)
    rcases hor with hq | h2p
    · exact pairCase hq
    by_cases hki : k = i
    · apply pairCase
      have h := hmax j
      rw [hki] at h ⊢
      unfold QGamePairScore.pr QGamePairScore.dg
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (f i - f j) + (g i - g j))]
      ring
    by_cases hkj : k = j
    · apply pairCase
      have h := hmax i
      rw [hkj] at h ⊢
      unfold QGamePairScore.pr QGamePairScore.dg
      rw [abs_of_nonpos (by linarith : (f i - f j) + (g i - g j) ≤ 0)]
      ring
    -- Third-message case: k ∉ {i, j}, 2p + q ≤ 1, d < D, q < p + D.
    have hDpos : 0 < QGamePairScore.DD f g i j w := lt_of_le_of_lt hd0 hdD
    have hDp := QGamePairScore.DD_le f g i j hf hg hwabs
    have hpq : QGamePairScore.pr f g i j ≤ f k + g k := by linarith
    have hqD : f k + g k < QGamePairScore.pr f g i j + QGamePairScore.DD f g i j w := by
      linarith
    obtain ⟨h, hh⟩ : ∃ h, h = (f k + g k - QGamePairScore.pr f g i j)
        / QGamePairScore.DD f g i j w := ⟨_, rfl⟩
    have hhD : h * QGamePairScore.DD f g i j w = f k + g k - QGamePairScore.pr f g i j := by
      rw [hh]; exact div_mul_cancel₀ _ hDpos.ne'
    have h0 : 0 ≤ h := by rw [hh]; exact div_nonneg (by linarith) hDpos.le
    have h1 : h < 1 := by rw [hh]; exact (div_lt_one hDpos).mpr (by linarith)
    have hqh : f k + g k = QGamePairScore.pr f g i j + h * QGamePairScore.DD f g i j w := by
      linarith
    have hsrc := QGameSource.source_third_message f g i j k hij hki hkj
      (w := w) (a := a) (h := h) (p := QGamePairScore.pr f g i j)
      (d := QGamePairScore.dg f g i j) (D := QGamePairScore.DD f g i j w)
      rfl rfl rfl hw0 hw1 ha0 ha1 hd0 hdD.le hDpos h0 h1.le hqh
    have hcomp : QPriceComponents.CompBound a
        (QGamePairScore.DD f g i j w *
          ((1 - a ^ 2) * (1 - (f k + g k - QGamePairScore.pr f g i j)
              / QGamePairScore.DD f g i j w)
            - QPriceComponents.Ga a ((f k + g k - QGamePairScore.pr f g i j)
              / QGamePairScore.DD f g i j w)))
        (f k + g k) (QGamePairScore.pr f g i j) (QGamePairScore.DD f g i j w) := by
      unfold QPriceComponents.CompBound
      exact ⟨hDpos, hDp, h2p, hpq, hqD, le_refl _⟩
    have hcb1 := (QPriceComponents.component_bound a _ _ _ _ ha0 ha1 hcomp).1
    rw [← hh] at hcb1
    have e : QGamePairScore.DD f g i j w * ((1 - a ^ 2) * (1 - h) - QPriceComponents.Ga a h)
        = s * QGamePairScore.DD f g i j w - s * (f k + g k - QGamePairScore.pr f g i j)
          - QGamePairScore.DD f g i j w * QPriceComponents.Ga a h := by
      rw [hs]
      linear_combination (-(1 - a ^ 2)) * hhD
    rw [G_eq_Ga a h ha0 ha1] at hsrc
    have hxe : 1 - s + s * w ^ 2 = a ^ 2 + (1 - a ^ 2) * w ^ 2 := by rw [hs]; ring
    rw [hxe]
    exact play_mono hsrc (le_refl _) (by linarith)

end QGameComponent

#print axioms QGameComponent.G_eq_Ga
#print axioms QGameComponent.component_upper
