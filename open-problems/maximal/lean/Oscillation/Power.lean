import Oscillation.Balls

set_option synthInstance.maxSize 512
namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure

variable {V : Type*}

def density (h : V → ℝ) (x : V) := Real.exp (-h x)

def power (m k : ℕ) (h : V → ℝ) (x : Domain V m k) : ℝ :=
  ∑ j, ∑ u, ∑ i, h (x j u i)

lemma power_nonneg {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (m k : ℕ) :
    ∀ x, 0 ≤ power m k h x :=
  fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ hh _

lemma power_scale [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → ℝ} {p : ℝ} (hh : ∀ t : ℝ, 0 < t → ∀ y, h (t • y) = t ^ p * h y)
    (m k : ℕ) (t : ℝ) (ht : 0 < t) (x : Domain V m k) :
    power m k h (t • x) = t ^ p * power m k h x := by
  simp only [power, Pi.smul_apply, hh _ ht, Finset.mul_sum]

lemma power_exp (h : V → ℝ) (a : ℝ) (m k : ℕ) (x : Domain V m k) :
    stacked m k (fun y ↦ density h y * a) x =
      Real.exp (-(power m k h x)) * ((a^m)^k)^m := by
  simp only [stacked, tensor, power, density, ← Finset.sum_neg_distrib, Real.exp_sum,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasureSpace V] [BorelSpace V] [IsAddHaarMeasure (volume : Measure V)]
  [FiniteDimensional ℝ V]

/-- Analytic obstruction expressed directly in terms of strict sublevel-ball averages. -/
theorem power_failure_of_sign_change {h : V → ℝ} {p : ℝ} (hc : Continuous h)
    (he : ∀ y, h (-y) = h y) (hnn : ∀ y, 0 ≤ h y)
    (hscale : ∀ t : ℝ, 0 < t → ∀ y, h (t • y) = t ^ p * h y)
    (hi : Integrable (density h))
    {v : V →L[ℝ] ℝ} {s : ℝ} (hs : 0 < s) (hneg : projected (density h) v s < 0)
    {C : ℝ} (hC : 0 < C) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ Failure C (ballTest (power m k h)) := by
  have hd : Continuous (density h) := by unfold density; fun_prop
  have hpos : 0 < ∫ y, density h y := integral_pos_of_integrable_nonneg_nonzero
    (x := 0) hd hi (fun _ ↦ (Real.exp_pos _).le) (Real.exp_ne_zero _)
  let a := (∫ y, density h y)⁻¹
  have ha : 0 < a := inv_pos.mpr hpos
  let g (y : V) := density h y * a
  have hg : Kernel g := by
    refine ⟨fun _ ↦ mul_nonneg (Real.exp_pos _).le ha.le, ?_, hi.mul_const a, ?_⟩
    · simp [g, density, he]
    · unfold g a
      rw [integral_mul_const, mul_inv_cancel₀ hpos.ne']
  have hproj : projected g v s < 0 := by
    convert mul_neg_of_neg_of_pos hneg ha using 1
    unfold projected g
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ ↦ by ring
  obtain ⟨m,k,hm,hk,hf⟩ := tensor_failure v hg hs hproj hC
  refine ⟨m,k,hm,hk,radial_failure (a := ((a^m)^k)^m) (by positivity)
    (power_nonneg hnn m k) ?_ (power_exp h a m k) ?_
    (stack_integrable hg m k) (stack_mass hg m k) hf⟩
  · exact fun t ht ↦ ⟨t^p, Real.rpow_pos_of_pos ht _, power_scale hscale _ _ t ht⟩
  · have hcont : Continuous g := hd.mul continuous_const
    exact (tensor_continuous (tensor_continuous (tensor_continuous hcont m) k) m).measurable

end
end Oscillation

