import Oscillation.Damping

namespace Oscillation
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace FourierTransform

variable {ι : Type*} [Fintype ι]

lemma cos_positive (a θ : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * Real.cos (θ i - θ j) := by
  let c (i : ι) := a i * Real.cos (θ i)
  let s (i : ι) := a i * Real.sin (θ i)
  have he (i j : ι) : a i * a j * Real.cos (θ i - θ j) = c i * c j + s i * s j := by
    rw [Real.cos_sub]
    unfold c s
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

def dampCos (g : V → ℝ) (c : ℝ) (x w : V) : ℝ :=
  (damp c x w * 𝓕 (fun y ↦ (g y : ℂ)) w).re

lemma dampCos_int {g : V → ℝ} (hi : Integrable g) {c : ℝ} (hc : 0 < c) (x : V) :
    Integrable (dampCos g c x) :=
  (damped_integrable hi.ofReal hc x).re

lemma dampCos_limit {g : V → ℝ} (hi : Integrable g) (hg : Continuous g) (x : V) :
    Tendsto (fun c : ℝ ↦ ∫ w, dampCos g c x w) atTop (𝓝 (g x)) := by
  have hp := damped_inversion hi.ofReal (by fun_prop) x
  have ht := (Complex.continuous_re.tendsto _).comp hp
  apply ht.congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  exact (integral_re (damped_integrable hi.ofReal hc x)).symm

lemma dampCos_positive {g : V → ℝ} (hi : Integrable g) (he : ∀ y, g (-y) = g y)
    (hp : ∀ w, 0 ≤ cosineTransform g w)
    (a : ι → ℝ) (x : ι → V) (c : ℝ) (w : V) :
    0 ≤ ∑ i, ∑ j, a i * a j * dampCos g c (x i - x j) w := by
  let θ (i : ι) := 2 * Real.pi * ⟪x i, w⟫
  let A := Real.exp (-c⁻¹ * ‖w‖ ^ 2) * cosineTransform g w
  have hA : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (hp _)
  have h (i j : ι) : a i * a j * dampCos g c (x i - x j) w =
      A * (a i * a j * Real.cos (θ i - θ j)) := by
    unfold dampCos A θ
    rw [transform_real hi he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, damp_re, inner_sub_left, mul_sub]
    ring
  simp only [h, ← Finset.mul_sum]
  exact mul_nonneg hA (cos_positive _ _)

lemma positive_definite {g : V → ℝ} (hi : Integrable g) (hg : Continuous g)
    (he : ∀ y, g (-y) = g y) (hp : ∀ w, 0 ≤ cosineTransform g w)
    (a : ι → ℝ) (x : ι → V) :
    0 ≤ ∑ i, ∑ j, a i * a j * g (x i - x j) := by
  have ht := tendsto_finset_sum Finset.univ fun i _ ↦
    tendsto_finset_sum Finset.univ fun j _ ↦
      (dampCos_limit hi hg (x i - x j)).const_mul (a i * a j)
  apply ge_of_tendsto ht
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  have h (i j : ι) := (dampCos_int hi hc (x i - x j)).const_mul (a i * a j)
  have hint (i : ι) := integrable_finset_sum Finset.univ (fun j _ ↦ h i j)
  have hnon := integral_nonneg (μ := volume)
    (f := fun w ↦ ∑ i, ∑ j, a i * a j * dampCos g c (x i - x j) w)
    (dampCos_positive hi he hp a x c)
  rw [integral_finset_sum Finset.univ (fun i _ ↦ hint i)] at hnon
  simp_rw [integral_finset_sum Finset.univ (fun j _ ↦ h _ j), integral_const_mul] at hnon
  exact hnon

end
end Oscillation

