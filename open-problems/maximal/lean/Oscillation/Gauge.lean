import Oscillation.Negative
import Mathlib.MeasureTheory.Constructions.HaarToSphere

namespace Oscillation
noncomputable section
open MeasureTheory Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every norm in finite-dimensional Euclidean coordinates has these properties.
The triangle inequality is not needed. -/
structure Gauge (N : V → ℝ) : Prop where
  continuous : Continuous N
  positive : ∀ x, x ≠ 0 → 0 < N x
  scale : ∀ t : ℝ, ∀ x, N (t • x) = |t| * N x

namespace Gauge

variable {N : V → ℝ}

@[simp] lemma zero (hN : Gauge N) : N 0 = 0 := by
  simpa using hN.scale 0 0

lemma nonneg (hN : Gauge N) (x : V) : 0 ≤ N x := by
  by_cases hx : x = 0
  · rw [hx,hN.zero]
  · exact (hN.positive _ hx).le

lemma even (hN : Gauge N) (x : V) : N (-x) = N x := by
  simpa using hN.scale (-1) x

lemma lower [Nontrivial V] [FiniteDimensional ℝ V] (hN : Gauge N) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ N x := by
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hN.continuous.continuousOn
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  refine ⟨N z,hN.positive z hz0,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,hN.zero]
  have hx0 := norm_pos_iff.mpr hx
  have hm : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0),
      inv_mul_cancel₀ hx0.ne']
  have hu : N z ≤ N (‖x‖⁻¹ • x) := hmin hm
  rw [hN.scale, abs_of_pos (inv_pos.mpr hx0), ← div_eq_inv_mul, le_div_iff₀ hx0] at hu
  exact hu

end Gauge

end
end Oscillation

namespace Oscillation
noncomputable section
open MeasureTheory Filter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
  {N : V → ℝ} {p : ℝ}

lemma gauge_density_integrable (hN : Gauge N) (hp : 1 ≤ p) :
    Integrable (density (fun x ↦ N x ^ p)) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨c,hc,hl⟩ := hN.lower
  let d := Module.finrank ℝ V - 1
  have hs : (-1:ℝ) < d := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hi : Integrable (fun x : V ↦ Real.exp (-(c^p) * ‖x‖^p)) := by
    apply (integrable_fun_norm_addHaar volume (f := fun y : ℝ ↦
      Real.exp (-(c^p) * y^p))).mpr
    simpa only [smul_eq_mul, Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hs hp (Real.rpow_pos_of_pos hc p)
  apply hi.mono
  · exact ((hN.continuous.rpow_const (fun _ ↦ Or.inr hp0)).neg.rexp).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    unfold density
    simp only [Real.norm_eq_abs, Real.abs_exp]
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff,
      ← Real.mul_rpow hc.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (mul_nonneg hc.le (norm_nonneg _)) (hl _) hp0

/-- The qualitative negative-type obstruction, with all integration and rescaling
steps included. The copies are indexed by Fin m × Fin k × Fin m in curried form. -/
theorem negative_type_obstruction {ι : Type*} [Fintype ι] (hN : Gauge N) (hp : 1 ≤ p)
    {a : ι → ℝ} (ha : ∑ i, a i = 0) {x : ι → V}
    (hbad : 0 < ∑ i, ∑ j, a i * a j * (N (x i - x j))^p)
    {C : ℝ} (hC : 0 < C) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧
      Failure C (ballTest (power m k (fun y ↦ N y ^ p))) := by
  have hp0 : 0 < p := by linarith
  refine power_failure hp0 (hN.continuous.rpow_const (fun _ ↦ Or.inr hp0.le))
    (fun y ↦ by rw [hN.even]) (fun y ↦ Real.rpow_nonneg (hN.nonneg _) _) ?_
    (gauge_density_integrable hN hp) ha hbad hC
  intro t ht y
  rw [hN.scale, abs_of_pos ht, Real.mul_rpow ht.le (hN.nonneg y)]

end
end Oscillation

