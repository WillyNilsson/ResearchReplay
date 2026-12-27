import Oscillation.Character

/-!
For a continuous integrable function, Fourier inversion with Gaussian damping does
not require integrability of its Fourier transform. This follows the Gaussian
calculation in Mathlib.Analysis.Fourier.Inversion.
-/
namespace Oscillation
noncomputable section
open MeasureTheory Filter Complex Real Module
open scoped Topology RealInnerProductSpace FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

def damp (c : ℝ) (x w : V) : ℂ :=
  Complex.exp (- (c : ℂ)⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪x,w⟫)

lemma damp_int {c : ℝ} (hc : 0 < c) (x : V) : Integrable (damp c x) :=
  GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _

lemma damped_inversion {f : V → ℂ} (hi : Integrable f) (hf : Continuous f) (x : V) :
    Tendsto (fun c : ℝ ↦ ∫ w, damp c x w * 𝓕 f w) atTop (𝓝 (f x)) := by
  apply (Real.tendsto_integral_gaussian_smul' hi (hf.continuousAt (x := x))).congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  have he : (∫ w, 𝓕 (damp c x) w * f w) = (∫ w, damp c x w * 𝓕 f w) := by
    simpa [smul_eq_mul] using
      (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
        Real.continuous_fourierChar continuous_inner (damp_int hc x) hi)
  rw [← he]
  congr with w
  unfold damp
  rw [fourier_gaussian_innerProductSpace' (by simpa), smul_eq_mul]
  simp only [div_inv_eq_mul]
  ring_nf

lemma damped_integrable {f : V → ℂ} (hi : Integrable f) {c : ℝ} (hc : 0 < c) (x : V) :
    Integrable (fun w ↦ damp c x w * 𝓕 f w) := by
  have hc' : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hi
  exact (damp_int hc x).mul_bdd hc'.aestronglyMeasurable
    (Eventually.of_forall fun w ↦ VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ V) f w)

def cosineTransform (g : V → ℝ) (w : V) : ℝ :=
  projected g (-(innerSL ℝ w)) (2 * π)

lemma transform_real {g : V → ℝ} (hi : Integrable g) (he : ∀ y, g (-y) = g y)
    (w : V) : 𝓕 (fun y ↦ (g y : ℂ)) w = (cosineTransform g w : ℂ) := by
  unfold cosineTransform
  rw [← projected_complex hi he, Real.fourier_eq]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm, real_inner_comm]
  rfl

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma damp_re (c : ℝ) (x w : V) :
    (damp c x w).re =
    Real.exp (-c⁻¹ * ‖w‖ ^ 2) * Real.cos (2 * π * ⟪x,w⟫) := by
  have h : damp c x w = (↑(Real.exp (-c⁻¹ * ‖w‖ ^ 2)) : ℂ) * cis (2 * π * ⟪x,w⟫) := by
    unfold damp cis
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cis_re]

end
end Oscillation

