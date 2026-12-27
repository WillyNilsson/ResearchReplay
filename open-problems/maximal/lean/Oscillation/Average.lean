import Oscillation.Cutoff

namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure Metric

variable {X W : Type*} [MeasureSpace X] [Fintype W]

lemma integral_mean {F : W → X → ℝ} (hi : ∀ w, Integrable (F w)) :
    (∫ x, mean fun w ↦ F w x) = mean (fun w ↦ ∫ x, F w x) := by
  unfold mean
  rw [integral_div, integral_finset_sum _ (f := F) (fun w _ ↦ hi w)]

lemma integrable_mean {F : W → X → ℝ} (hi : ∀ w, Integrable (F w)) :
    Integrable (fun x ↦ mean fun w ↦ F w x) :=
  (integrable_finset_sum Finset.univ (f := F) (fun w _ ↦ hi w)).div_const _

lemma finite_average {F : W → X → ℝ} (hi : ∀ w, Integrable (F w))
    {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hapos : 0 < volume.real A) (hvol : volume.real B ≤ 2 * volume.real A)
    {E : W → Set X} (he : ∀ w, MeasurableSet (E w)) (hes : ∀ w, E w ⊆ A)
    (hf : ∀ x, mean (fun w ↦ F w x) = B.indicator (1 : X → ℝ) x)
    (hh : ∀ x ∈ A, 1/2 ≤ mean (fun w ↦ (E w).indicator (1 : X → ℝ) x))
    {L C : ℝ} (hC : 0 < C) (hL : 4*C < L) :
    ∃ w, C * (∫ x, F w x) < L * volume.real (E w) := by
  have ha' : volume A ≠ ⊤ := by
    intro ht
    simp [real_def, ht] at hapos
  have hint (w : W) : Integrable ((E w).indicator (1 : X → ℝ)) :=
    (integrable_indicator_iff (he w)).mpr
      (integrableOn_const (ne_top_of_le_ne_top ha' (measure_mono (hes w))))
  have hmass : mean (fun w ↦ ∫ x, F w x) = volume.real B := by
    rw [← integral_mean hi]
    simp only [hf, integral_indicator_one hb]
  have hgood : 1/2 * volume.real A ≤ mean (fun w ↦ volume.real (E w)) := by
    have hu := ((integrable_indicator_iff ha).mpr (integrableOn_const (C := (1:ℝ)) ha')).const_mul
      ((1:ℝ)/2)
    have h := integral_mono hu (integrable_mean hint) (by
      intro x
      by_cases hx : x ∈ A
      · simpa [hx] using hh x hx
      · simp only [Set.indicator_of_notMem hx, mul_zero]
        exact mean_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [integral_const_mul, integral_mean hint] at h
    change 1/2 * (∫ x, A.indicator (1 : X → ℝ) x) ≤ _ at h
    simpa only [integral_indicator_one ha, integral_indicator_one (he _)] using h
  by_contra! h
  have h' := mean_mono h
  rw [mean_const_mul, mean_const_mul, hmass] at h'
  have hL' : 0 < L := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hvol hC.le, mul_lt_mul_of_pos_right hL hapos,
    mul_le_mul_of_nonneg_left hgood hL'.le]

end
end Oscillation

