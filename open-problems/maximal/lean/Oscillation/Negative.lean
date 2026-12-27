import Oscillation.Power
import Oscillation.Positive

namespace Oscillation
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

lemma exp_slope (b : ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (-(t*b)) - 1)) (𝓝[>] 0) (𝓝 (-b)) := by
  have hd := (((hasDerivAt_id (0:ℝ)).mul_const b).neg.exp).tendsto_slope_zero_right
  simpa only [smul_eq_mul, zero_add, Pi.neg_apply, id_eq, zero_mul, neg_zero, Real.exp_zero, one_mul] using hd

lemma negative_of_pd (a : ι → ℝ) (ha : ∑ i, a i = 0) (b : ι → ι → ℝ)
    (hp : ∀ t : ℝ, 0 < t →
      0 ≤ ∑ i, ∑ j, a i * a j * Real.exp (-(t * b i j))) :
    ∑ i, ∑ j, a i * a j * b i j ≤ 0 := by
  have h := tendsto_finset_sum Finset.univ fun i _ ↦
    tendsto_finset_sum Finset.univ fun j _ ↦ (exp_slope (b i j)).const_mul (a i * a j)
  have hn : 0 ≤ ∑ i, ∑ j, a i * a j * -b i j := by
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hh := mul_nonneg (inv_nonneg.mpr ht.le) (hp t ht)
    simp only [mul_left_comm (a _ * a _) t⁻¹, ← Finset.mul_sum]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, mul_zero,
      sub_zero]
    exact hh
  simpa [mul_neg, Finset.sum_neg_distrib] using hn

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- A single strict failure of p-negative type gives a sign-changing projected
Fourier transform of exp(-h). The function h is already the p-th power. -/
theorem sign_change {h : V → ℝ} {p : ℝ} (hp : 0 < p) (hc : Continuous h)
    (he : ∀ y, h (-y) = h y)
    (hscale : ∀ t : ℝ, 0 < t → ∀ y, h (t • y) = t ^ p * h y)
    (hi : Integrable (density h))
    {a : ι → ℝ} (ha : ∑ i, a i = 0) {x : ι → V}
    (hbad : 0 < ∑ i, ∑ j, a i * a j * h (x i - x j)) :
    ∃ w, cosineTransform (density h) w < 0 := by
  by_contra! hpos
  apply hbad.not_ge
  apply negative_of_pd a ha (fun i j ↦ h (x i - x j))
  intro t ht
  have hd : Continuous (density h) := by unfold density; fun_prop
  have he' : ∀ y, density h (-y) = density h y := by simp [density, he]
  have hpd := positive_definite hi hd he' hpos a (fun i ↦ t^p⁻¹ • x i)
  simpa only [← smul_sub, density, hscale _ (Real.rpow_pos_of_pos ht _),
    Real.rpow_inv_rpow ht.le hp.ne'] using hpd

/-- Dimension-free weak estimates for the powered sums imply negative type.
No assumptions on the angular coordinates beyond the displayed hypotheses are used. -/
theorem power_failure {h : V → ℝ} {p : ℝ} (hp : 0 < p) (hc : Continuous h)
    (he : ∀ y, h (-y) = h y) (hnn : ∀ y, 0 ≤ h y)
    (hscale : ∀ t : ℝ, 0 < t → ∀ y, h (t • y) = t ^ p * h y)
    (hi : Integrable (density h))
    {a : ι → ℝ} (ha : ∑ i, a i = 0) {x : ι → V}
    (hbad : 0 < ∑ i, ∑ j, a i * a j * h (x i - x j))
    {C : ℝ} (hC : 0 < C) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ Failure C (ballTest (power m k h)) := by
  obtain ⟨w, hw⟩ := sign_change hp hc he hscale hi ha hbad
  exact power_failure_of_sign_change hc he hnn hscale hi
    (v := -(innerSL ℝ w)) (mul_pos (by norm_num) Real.pi_pos) hw hC

end
end Oscillation

