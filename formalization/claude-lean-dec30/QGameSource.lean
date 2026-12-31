-- Scope (QGameSource): source realization in the third-message case.
-- `dd_z` proves D(z(t)) = sqrt((1-t²)D² + t²d²) and its squared form.
-- `branch` shows overlap z(t) realizes q + L(t), using the pair guesses or the constant guess.
-- `source_third_message` mixes the explicit split from QSourceSplit.source_split.
-- The local definitions of the manuscript appear as equation hypotheses on p, d, D.
-- Nothing about `play` is assumed.

import QGameCore
import QGamePairScore
import QGameMix
import QHelstrom
import QSourceSplit
import QMeanOverlap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QGameSource

open QGameCore

/-- Helstrom value at overlap z(t) = sqrt(w² + (1-w²)t²). -/
theorem dd_z (aa bb w t D d : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : d = |aa + bb| / 2) (hD : D = QHelstrom.dd aa bb w) :
    (QHelstrom.dd aa bb (Real.sqrt (w^2 + (1 - w^2) * t^2)))^2
        = (1 - t^2) * D^2 + t^2 * d^2 ∧
      QHelstrom.dd aa bb (Real.sqrt (w^2 + (1 - w^2) * t^2))
        = Real.sqrt ((1 - t^2) * D^2 + t^2 * d^2) := by
  have hw2 : w^2 ≤ 1 := by nlinarith
  have ht2 : t^2 ≤ 1 := by nlinarith
  have harg0 : 0 ≤ w^2 + (1 - w^2) * t^2 :=
    add_nonneg (sq_nonneg w) (mul_nonneg (by linarith) (sq_nonneg t))
  have hz2 : (Real.sqrt (w^2 + (1 - w^2) * t^2))^2 = w^2 + (1 - w^2) * t^2 :=
    Real.sq_sqrt harg0
  have hD2 : D^2 = ((aa - bb)/2)^2 * (1 - w^2) + ((aa + bb)/2)^2 * w^2 := by
    rw [hD]
    unfold QHelstrom.dd
    exact Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hd2 : d^2 = ((aa + bb)/2)^2 := by
    rw [hd, show (|aa + bb| / 2)^2 = |aa + bb|^2 / 4 by ring, sq_abs]
    ring
  have hE : QHelstrom.dd aa bb (Real.sqrt (w^2 + (1 - w^2) * t^2))
      = Real.sqrt ((1 - t^2) * D^2 + t^2 * d^2) := by
    unfold QHelstrom.dd
    congr 1
    linear_combination (((aa + bb)/2)^2 - ((aa - bb)/2)^2) * hz2
      - (1 - t^2) * hD2 - t^2 * hd2
  refine ⟨?_, hE⟩
  rw [hE]
  exact Real.sq_sqrt (add_nonneg (mul_nonneg (by linarith) (sq_nonneg D))
    (mul_nonneg (sq_nonneg t) (sq_nonneg d)))

/-- Each branch: at overlap z(t), q + L(t) is playable (two guesses or constant guess). -/
theorem branch {I : Type} [Fintype I] [DecidableEq I] (f g : I → ℝ) (i j k : I)
    {w h D d p t : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hp : p = (f i + g i + f j + g j) / 2)
    (hd : d = |(f i - f j) + (g i - g j)| / 2)
    (hD : D = QHelstrom.dd (f i - f j) (g i - g j) w)
    (hq : f k + g k = p + h * D) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    play (Real.sqrt (w^2 + (1 - w^2) * t^2)) f g (f k + g k + QSourceSplit.L D d h t) := by
  have hw2 : w^2 ≤ 1 := by nlinarith
  have ht2 : t^2 ≤ 1 := by nlinarith
  have harg0 : 0 ≤ w^2 + (1 - w^2) * t^2 :=
    add_nonneg (sq_nonneg w) (mul_nonneg (by linarith) (sq_nonneg t))
  have harg1 : w^2 + (1 - w^2) * t^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw2) (sub_nonneg.mpr ht2)]
  have hE := (dd_z (f i - f j) (g i - g j) w t D d hw0 hw1 ht0 ht1 hd hD).2
  obtain ⟨z, hz⟩ : ∃ z, z = Real.sqrt (w^2 + (1 - w^2) * t^2) := ⟨_, rfl⟩
  rw [← hz] at hE ⊢
  have hz0 : 0 ≤ z := by rw [hz]; exact Real.sqrt_nonneg _
  have hz1 : z ≤ 1 := by
    have := Real.sqrt_le_sqrt harg1
    rw [Real.sqrt_one] at this
    rw [hz]; exact this
  have hzabs : |z| ≤ 1 := by rw [abs_of_nonneg hz0]; exact hz1
  have hpair := QGamePairScore.play_pair f g i j hzabs
  have hpr : QGamePairScore.pr f g i j = p := by
    unfold QGamePairScore.pr; exact hp.symm
  have hdg : QGamePairScore.dg f g i j = d := by
    unfold QGamePairScore.dg; exact hd.symm
  have hDD : QGamePairScore.DD f g i j z = Real.sqrt ((1 - t^2) * D^2 + t^2 * d^2) := by
    unfold QGamePairScore.DD; exact hE
  rw [hpr, hdg, hDD] at hpair
  have hconst := play_const z f g k hzabs
  unfold QSourceSplit.L
  rcases le_total (Real.sqrt ((1 - t^2) * D^2 + t^2 * d^2) - h * D) 0 with hle | hle
  · rw [max_eq_left hle]
    exact play_mono hconst (le_refl _) (by linarith)
  · rw [max_eq_right hle]
    exact play_mono hpair (le_refl _)
      (by linarith [hq, le_max_right d (Real.sqrt ((1 - t^2) * D^2 + t^2 * d^2))])

/-- Scope: third-message case.  With q = f k + g k = p + h D, the source overlap
sqrt(a² + (1-a²) w²) realizes q + D * G_a(h). -/
theorem source_third_message {I : Type} [Fintype I] [DecidableEq I] (f g : I → ℝ)
    (i j k : I) (_hij : i ≠ j) (_hki : k ≠ i) (_hkj : k ≠ j)
    {w a h p d D : ℝ}
    (hp : p = (f i + g i + f j + g j) / 2)
    (hd : d = |(f i - f j) + (g i - g j)| / 2)
    (hD : D = QHelstrom.dd (f i - f j) (g i - g j) w)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hd0 : 0 ≤ d) (hdD : d ≤ D) (_hDpos : 0 < D) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hq : f k + g k = p + h * D) :
    play (Real.sqrt (a^2 + (1 - a^2) * w^2)) f g (f k + g k + D * QSourceSplit.G a h) := by
  obtain ⟨p0, t, hp0, hp1, ht0, ht1, hmean, hpay⟩ :=
    QSourceSplit.source_split a h D d ha0 ha1 hh0 hh1 hd0 hdD
  have hb1 := branch f g i j k hw0 hw1 hp hd hD hq ht0 ht1
  have hb2 := branch f g i j k hw0 hw1 hp hd hD hq (by norm_num : (0:ℝ) ≤ 1) (le_refl 1)
  have e1 : w^2 + (1 - w^2) * (1:ℝ)^2 = 1 := by ring
  rw [e1, Real.sqrt_one] at hb2
  have hw2 : w^2 ≤ 1 := by nlinarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = 1 - w^2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsdef]; linarith
  have hs1 : s ≤ 1 := by rw [hsdef]; nlinarith [sq_nonneg w]
  have hX : Real.sqrt (a^2 + (1 - a^2) * w^2) = QMeanOverlap.xs s a := by
    rw [hsdef]; unfold QMeanOverlap.xs; congr 1; ring
  have hZ : Real.sqrt (w^2 + (1 - w^2) * t^2) = QMeanOverlap.xs s t := by
    rw [hsdef]; unfold QMeanOverlap.xs; congr 1; ring
  have hone : QMeanOverlap.xs s 1 = 1 := by
    unfold QMeanOverlap.xs
    rw [show 1 - s + s * (1:ℝ)^2 = 1 by ring, Real.sqrt_one]
  rw [hZ] at hb1
  rw [hX]
  have sup1 := QMeanOverlap.support hs0 hs1 ha0.le ht0
  have sup2 := QMeanOverlap.support hs0 hs1 ha0.le (zero_le_one : (0:ℝ) ≤ 1)
  rw [hone] at sup2
  have hXsq := QMeanOverlap.xs_sq hs0 hs1 a
  have hX0 : 0 ≤ QMeanOverlap.xs s a := Real.sqrt_nonneg _
  have hZ0 : 0 ≤ QMeanOverlap.xs s t := Real.sqrt_nonneg _
  have hq0 : 0 ≤ 1 - p0 := by linarith
  have hR0 : 0 ≤ p0 * QMeanOverlap.xs s t + (1 - p0) * 1 :=
    add_nonneg (mul_nonneg hp0 hZ0) (mul_nonneg hq0 (by norm_num))
  have key : QMeanOverlap.xs s a * (p0 * QMeanOverlap.xs s t + (1 - p0) * 1)
        - QMeanOverlap.xs s a ^ 2
      = p0 * (QMeanOverlap.xs s a * QMeanOverlap.xs s t - (1 - s + s * a * t))
        + (1 - p0) * (QMeanOverlap.xs s a * 1 - (1 - s + s * a * 1)) := by
    linear_combination (-1) * hXsq + s * a * hmean
  have hn1 := mul_nonneg hp0 (sub_nonneg.mpr sup1)
  have hn2 := mul_nonneg hq0 (sub_nonneg.mpr sup2)
  have hXR : QMeanOverlap.xs s a ^ 2
      ≤ QMeanOverlap.xs s a * (p0 * QMeanOverlap.xs s t + (1 - p0) * 1) := by
    linarith
  have hle : QMeanOverlap.xs s a ≤ p0 * QMeanOverlap.xs s t + (1 - p0) * 1 := by
    by_contra hc
    have hc' := not_le.mp hc
    have hXpos : 0 < QMeanOverlap.xs s a := lt_of_le_of_lt hR0 hc'
    have hm := mul_lt_mul_of_pos_left hc' hXpos
    have hsq : QMeanOverlap.xs s a ^ 2 = QMeanOverlap.xs s a * QMeanOverlap.xs s a := sq _
    linarith
  have habs : |QMeanOverlap.xs s a| ≤ |p0 * QMeanOverlap.xs s t + (1 - p0) * 1| := by
    rw [abs_of_nonneg hX0, abs_of_nonneg hR0]
    exact hle
  have e2 : p0 * (f k + g k + QSourceSplit.L D d h t)
        + (1 - p0) * (f k + g k + QSourceSplit.L D d h 1)
      = f k + g k + (p0 * QSourceSplit.L D d h t + (1 - p0) * QSourceSplit.L D d h 1) := by
    ring
  exact play_convex_mono hb1 hb2 hp0 hp1 habs (by linarith)

end QGameSource

#print axioms QGameSource.dd_z
#print axioms QGameSource.branch
#print axioms QGameSource.source_third_message
