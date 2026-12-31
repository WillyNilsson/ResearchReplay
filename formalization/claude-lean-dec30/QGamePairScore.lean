import QGameCore
import QGameMix
import QHelstrom
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QGamePairScore

open QGameCore

variable {I : Type} [Fintype I]

/-- p = (f i + g i + f j + g j)/2. -/
noncomputable def pr (f g : I → ℝ) (i j : I) : ℝ := (f i + g i + f j + g j) / 2

/-- d = |a+b|/2 with a = f i - f j, b = g i - g j. -/
noncomputable def dg (f g : I → ℝ) (i j : I) : ℝ := |(f i - f j) + (g i - g j)| / 2

/-- l = |a-b|/2 with a = f i - f j, b = g i - g j. -/
noncomputable def lg (f g : I → ℝ) (i j : I) : ℝ := |(f i - f j) - (g i - g j)| / 2

/-- D w = QHelstrom.dd a b w. -/
noncomputable def DD (f g : I → ℝ) (i j : I) (w : ℝ) : ℝ :=
  QHelstrom.dd (f i - f j) (g i - g j) w

/-- Scope: any law with marginals supported on {i, j} (i ≠ j) scores at most p + max d (D w). -/
theorem score_le_pair (f g : I → ℝ) (i j : I) (hij : i ≠ j) {w : ℝ} {P Q H : I → ℝ}
    (hL : Law w P Q H) (hsupp : ∀ k, k ≠ i → k ≠ j → P k = 0 ∧ Q k = 0) :
    score f g P Q ≤ pr f g i j + max (dg f g i j) (DD f g i j w) := by
  obtain ⟨h1, h2, hs⟩ := QGameMix.law_two_support f g i j hij hL hsupp
  have hu := QHelstrom.upper (f i - f j) (g i - g j) w (P i) (Q i) (H i) h1 h2
  have hu' : (f i - f j) * (P i - 1/2) + (g i - g j) * (Q i - 1/2)
      ≤ max (dg f g i j) (DD f g i j w) := hu
  rw [hs]
  have key : f i * P i + g i * Q i + f j * (1 - P i) + g j * (1 - Q i)
      = pr f g i j + ((f i - f j) * (P i - 1/2) + (g i - g j) * (Q i - 1/2)) := by
    unfold pr; ring
  rw [key]
  linarith

/-- Scope: for |w| ≤ 1, the pair value p + max d (D w) is playable (attained by two guesses). -/
theorem play_pair [DecidableEq I] (f g : I → ℝ) (i j : I) {w : ℝ} (hw : |w| ≤ 1) :
    play w f g (pr f g i j + max (dg f g i j) (DD f g i j w)) := by
  obtain ⟨x, y, c, h1, h2, he⟩ := QHelstrom.attained (f i - f j) (g i - g j) w hw
  have hp := QGameMix.play_two w f g i j x y c h1 h2
  refine play_mono hp (le_refl _) (le_of_eq ?_)
  unfold pr dg DD
  rw [← he]
  ring

theorem dg_nonneg (f g : I → ℝ) (i j : I) : 0 ≤ dg f g i j := by
  unfold dg
  have := abs_nonneg ((f i - f j) + (g i - g j))
  linarith

theorem lg_nonneg (f g : I → ℝ) (i j : I) : 0 ≤ lg f g i j := by
  unfold lg
  have := abs_nonneg ((f i - f j) - (g i - g j))
  linarith

theorem dg_le (f g : I → ℝ) (i j : I) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) :
    dg f g i j ≤ pr f g i j := by
  unfold dg pr
  have h : |(f i - f j) + (g i - g j)| ≤ f i + g i + f j + g j :=
    abs_le.mpr ⟨by linarith [hf i, hf j, hg i, hg j], by linarith [hf i, hf j, hg i, hg j]⟩
  linarith

theorem lg_le (f g : I → ℝ) (i j : I) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) :
    lg f g i j ≤ pr f g i j := by
  unfold lg pr
  have h : |(f i - f j) - (g i - g j)| ≤ f i + g i + f j + g j :=
    abs_le.mpr ⟨by linarith [hf i, hf j, hg i, hg j], by linarith [hf i, hf j, hg i, hg j]⟩
  linarith

/-- Scope: prior facts. With f, g ≥ 0, total mass 1, and q = f k + g k maximal,
d ≤ p, l ≤ p, p + d ≤ q, and q = p + d ∨ 2p + q ≤ 1. -/
theorem prior_bounds (f g : I → ℝ) (i j k : I) (hij : i ≠ j)
    (hf : ∀ m, 0 ≤ f m) (hg : ∀ m, 0 ≤ g m) (hsum : ∑ m, (f m + g m) = 1)
    (hmax : ∀ m, f m + g m ≤ f k + g k) :
    dg f g i j ≤ pr f g i j ∧ lg f g i j ≤ pr f g i j ∧
    pr f g i j + dg f g i j ≤ f k + g k ∧
    (f k + g k = pr f g i j + dg f g i j ∨ 2 * pr f g i j + (f k + g k) ≤ 1) := by
  classical
  refine ⟨dg_le f g i j hf hg, lg_le f g i j hf hg, ?_, ?_⟩
  · unfold pr dg
    have hi := hmax i
    have hj := hmax j
    have h : |(f i - f j) + (g i - g j)| ≤ 2 * (f k + g k) - (f i + g i + f j + g j) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · by_cases hki : k = i
    · left
      have h := hmax j
      rw [hki] at h ⊢
      unfold pr dg
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (f i - f j) + (g i - g j))]
      ring
    · by_cases hkj : k = j
      · left
        have h := hmax i
        rw [hkj] at h ⊢
        unfold pr dg
        rw [abs_of_nonpos (by linarith : (f i - f j) + (g i - g j) ≤ 0)]
        ring
      · right
        have hsub : ∑ m ∈ ({i, j, k} : Finset I), (f m + g m) ≤ ∑ m, (f m + g m) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun m _ _ => add_nonneg (hf m) (hg m))
        have hthree : ∑ m ∈ ({i, j, k} : Finset I), (f m + g m)
            = (f i + g i) + ((f j + g j) + (f k + g k)) := by
          rw [Finset.sum_insert (by simp [hij, Ne.symm hki]),
            Finset.sum_insert (by simp [Ne.symm hkj]), Finset.sum_singleton]
        unfold pr
        linarith

theorem lg_sq (f g : I → ℝ) (i j : I) :
    ((f i - f j - (g i - g j)) / 2)^2 = (lg f g i j)^2 := by
  unfold lg
  rw [show (|(f i - f j) - (g i - g j)| / 2)^2
      = |(f i - f j) - (g i - g j)|^2 / 4 by ring, sq_abs]
  ring

theorem dg_sq (f g : I → ℝ) (i j : I) :
    ((f i - f j + (g i - g j)) / 2)^2 = (dg f g i j)^2 := by
  unfold dg
  rw [show (|(f i - f j) + (g i - g j)| / 2)^2
      = |(f i - f j) + (g i - g j)|^2 / 4 by ring, sq_abs]
  ring

/-- Scope: with f, g ≥ 0 and |w| ≤ 1, D w ≤ p. -/
theorem DD_le (f g : I → ℝ) (i j : I) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    {w : ℝ} (hw : |w| ≤ 1) : DD f g i j w ≤ pr f g i j := by
  have hw2 : w^2 ≤ 1 := by nlinarith [sq_abs w, abs_nonneg w]
  have h1w : 0 ≤ 1 - w^2 := by linarith
  have hd := dg_le f g i j hf hg
  have hl := lg_le f g i j hf hg
  have hd0 := dg_nonneg f g i j
  have hl0 := lg_nonneg f g i j
  have hp0 : 0 ≤ pr f g i j := le_trans hd0 hd
  have hl2 : (lg f g i j)^2 ≤ (pr f g i j)^2 := by
    nlinarith [mul_le_mul hl hl hl0 hp0]
  have hd2 : (dg f g i j)^2 ≤ (pr f g i j)^2 := by
    nlinarith [mul_le_mul hd hd hd0 hp0]
  have hE : (lg f g i j)^2 * (1 - w^2) + (dg f g i j)^2 * w^2 ≤ (pr f g i j)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl2) h1w,
      mul_nonneg (sub_nonneg.mpr hd2) (sq_nonneg w)]
  unfold DD QHelstrom.dd
  rw [lg_sq, dg_sq]
  calc Real.sqrt ((lg f g i j)^2 * (1 - w^2) + (dg f g i j)^2 * w^2)
      ≤ Real.sqrt ((pr f g i j)^2) := Real.sqrt_le_sqrt hE
    _ = pr f g i j := Real.sqrt_sq hp0

/-- Scope: with f, g ≥ 0, |w| ≤ 1, d < p, p > 0 and D w = p, necessarily w = 0. -/
theorem DD_eq_forces_zero (f g : I → ℝ) (i j : I) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    {w : ℝ} (hw : |w| ≤ 1) (hdp : dg f g i j < pr f g i j) (hp : 0 < pr f g i j)
    (hD : DD f g i j w = pr f g i j) : w = 0 := by
  have hw2 : w^2 ≤ 1 := by nlinarith [sq_abs w, abs_nonneg w]
  have h1w : 0 ≤ 1 - w^2 := by linarith
  have hl := lg_le f g i j hf hg
  have hd0 := dg_nonneg f g i j
  have hl0 := lg_nonneg f g i j
  have hl2 : (lg f g i j)^2 ≤ (pr f g i j)^2 := by
    nlinarith [mul_le_mul hl hl hl0 (le_of_lt hp)]
  have hB : 0 < (pr f g i j)^2 - (dg f g i j)^2 := by
    nlinarith [mul_lt_mul'' hdp hdp hd0 hd0]
  have hE0 : 0 ≤ (lg f g i j)^2 * (1 - w^2) + (dg f g i j)^2 * w^2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) h1w) (mul_nonneg (sq_nonneg _) (sq_nonneg w))
  unfold DD QHelstrom.dd at hD
  rw [lg_sq, dg_sq] at hD
  have hsq : (lg f g i j)^2 * (1 - w^2) + (dg f g i j)^2 * w^2 = (pr f g i j)^2 := by
    rw [← hD]
    exact (Real.sq_sqrt hE0).symm
  have hw0 : w^2 = 0 := by
    by_contra hne
    have hpos : 0 < w^2 := lt_of_le_of_ne (sq_nonneg w) (Ne.symm hne)
    have := mul_pos hB hpos
    nlinarith [mul_nonneg (sub_nonneg.mpr hl2) h1w]
  exact (pow_eq_zero_iff (by norm_num)).mp hw0

end QGamePairScore

#print axioms QGamePairScore.score_le_pair
#print axioms QGamePairScore.play_pair
#print axioms QGamePairScore.prior_bounds
#print axioms QGamePairScore.DD_le
#print axioms QGamePairScore.DD_eq_forces_zero
