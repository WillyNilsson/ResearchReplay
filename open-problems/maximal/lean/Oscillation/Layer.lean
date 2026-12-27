import Oscillation.Analysis

namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter

variable {X : Type*} [MeasureSpace X]

lemma layer_comparison {H F : X → ℝ} (hHm : Measurable H) (hH : ∀ x, 0 ≤ H x)
    (hi : Integrable H) (hmass : (∫ x, H x) = 1)
    (hFm : Measurable F) (hF : ∀ x, 0 ≤ F x)
    {L : ℝ} (hL : 0 < L) (hl : L < ∫ x, H x * F x) :
    ∃ r : ℝ, 0 < r ∧ L * volume.real {y | r < H y} < ∫ y in {y | r < H y}, F y := by
  let μ : Measure X := volume.withDensity fun x ↦ ENNReal.ofReal (F x)
  have he : (∫ x, H x ∂μ) = ∫ x, H x * F x := by
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul hFm.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hF _), mul_comm]
  rw [← he] at hl
  have hj : Integrable H μ := by
    by_contra hn
    rw [integral_undef hn] at hl
    linarith
  have hr (r : ℝ) : μ.real {x | r < H x} = ∫ x in {x | r < H x}, F x := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF) hFm.aestronglyMeasurable]
    rw [real_def]
    unfold μ
    rw [withDensity_apply _ (measurableSet_lt measurable_const hHm)]
  rw [hj.integral_eq_integral_meas_lt (Eventually.of_forall hH)] at hl
  rw [hi.integral_eq_integral_meas_lt (Eventually.of_forall hH)] at hmass
  by_contra! h
  have h1 : Integrable (fun r : ℝ ↦ μ.real {x | r < H x})
      (volume.restrict (Set.Ioi 0)) := by
    by_contra hn
    rw [integral_undef hn] at hl
    linarith
  have h2 : Integrable (fun r : ℝ ↦ volume.real {x | r < H x})
      (volume.restrict (Set.Ioi 0)) := by
    by_contra hn
    rw [integral_undef hn] at hmass
    norm_num at hmass
  have hle := integral_mono_ae h1 (h2.const_mul L) (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr'
    exact (hr r).le.trans (h r hr'))
  rw [integral_const_mul, hmass, mul_one] at hle
  exact hl.not_ge hle

end
end Oscillation

