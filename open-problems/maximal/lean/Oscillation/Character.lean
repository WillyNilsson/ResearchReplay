import Oscillation.Analysis

namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology RealInnerProductSpace FourierTransform

def cis (a : ℝ) : ℂ := Complex.exp (a * Complex.I)
@[simp] lemma cis_re (a : ℝ) : (cis a).re = Real.cos a := Complex.exp_ofReal_mul_I_re _
@[simp] lemma cis_im (a : ℝ) : (cis a).im = Real.sin a := Complex.exp_ofReal_mul_I_im _
@[simp] lemma norm_cis (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma cis_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    cis (∑ i, f i) = ∏ i, cis (f i) := by
  simp only [cis, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

@[fun_prop] lemma cis_continuous : Continuous cis := by
  unfold cis
  fun_prop

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasureSpace V] [BorelSpace V]

omit [NormedSpace ℝ V] in
lemma cis_integrable {g : V → ℝ} (hg : Integrable g) {v : V → ℝ}
    (hv : Continuous v) : Integrable (fun y ↦ (g y : ℂ) * cis (v y)) := by
  apply hg.ofReal.mul_bdd (cis_continuous.comp hv).aestronglyMeasurable (c := 1)
  exact Eventually.of_forall fun _ ↦ le_of_eq (norm_cis _)

omit [NormedSpace ℝ V] in
lemma cos_integral {g : V → ℝ} (hg : Integrable g) {v : V → ℝ} (hv : Continuous v) :
    (∫ y, g y * Real.cos (v y)) = (∫ y, (g y : ℂ) * cis (v y)).re := by
  simpa [RCLike.re_to_complex] using integral_re (cis_integrable hg hv)

omit [NormedSpace ℝ V] in
lemma sin_integral {g : V → ℝ} (hg : Integrable g) {v : V → ℝ} (hv : Continuous v) :
    (∫ y, g y * Real.sin (v y)) = (∫ y, (g y : ℂ) * cis (v y)).im := by
  simpa [RCLike.im_to_complex] using integral_im (cis_integrable hg hv)

def projected (g : V → ℝ) (v : V →L[ℝ] ℝ) (s : ℝ) : ℝ :=
  ∫ y, g y * Real.cos (s * v y)

omit [BorelSpace V] in
lemma projected_zero (g : V → ℝ) (v : V →L[ℝ] ℝ) :
    projected g v 0 = ∫ y, g y := by simp [projected]

omit [BorelSpace V] in
lemma projected_bound {g : V → ℝ} (hg : Integrable g) (hpos : ∀ y, 0 ≤ g y)
    (v : V →L[ℝ] ℝ) (s : ℝ) : |projected g v s| ≤ ∫ y, g y := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hg (Eventually.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos y)]
    exact mul_le_of_le_one_right (hpos y) (Real.abs_cos_le_one _))

lemma projected_continuous {g : V → ℝ} (hg : Integrable g)
    (v : V →L[ℝ] ℝ) : Continuous (projected g v) := by
  apply continuous_of_dominated (bound := fun x ↦ ‖g x‖)
  · intro s
    exact hg.aestronglyMeasurable.mul
      (show Continuous (fun y ↦ Real.cos (s * v y)) by fun_prop).aestronglyMeasurable
  · intro s
    exact Eventually.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  · exact hg.norm
  · exact Eventually.of_forall fun y ↦ by fun_prop

variable [IsAddHaarMeasure (volume : Measure V)] [FiniteDimensional ℝ V]

lemma projected_complex {g : V → ℝ} (hg : Integrable g) (he : ∀ y, g (-y) = g y)
    (v : V →L[ℝ] ℝ) (s : ℝ) :
    (∫ y, (g y : ℂ) * cis (s * v y)) = (projected g v s : ℂ) := by
  have hc : Continuous (fun y ↦ s * v y) := by fun_prop
  apply Complex.ext
  · exact (cos_integral hg hc).symm
  · rw [← sin_integral hg hc, Complex.ofReal_im]
    have h := integral_neg_eq_self (fun y ↦ g y * Real.sin (s * v y)) volume
    simp only [he, map_neg, mul_neg, Real.sin_neg, integral_neg] at h
    linarith

end
end Oscillation

