import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Operator.NNNorm

open scoped BigOperators

namespace Maurey

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The moment argument in section 8.4 needs only the positive linear
expectation of the two statistics on their span. The stated positivity
condition holds for integrable statistics under a positive measure. -/
theorem exists_normalized_outcome_of_moments (D : Seminorm ℝ V)
    (P : V →ₗ[ℝ] E) (Q : V →ₗ[ℝ] (E →L[ℝ] ℝ)) (A pairMean testSecond : ℝ)
    (hP : ∀ v, ‖P v‖ ≤ A * D v) (hQ : ∀ v, ‖Q v‖ ≤ A * D v)
    (hpositive : ∀ a b : ℝ,
      (∀ v, 0 ≤ a * Q v (P v) + b * (D v)^2) →
      0 ≤ a * pairMean + b * testSecond)
    (hpair : 1 / 4 ≤ pairMean) (htest : testSecond < 1) :
    ∃ v, D v = 1 ∧ 1 / 4 < Q v (P v) ∧ ‖P v‖ ≤ A ∧ ‖Q v‖ ≤ A := by
  have hex : ∃ v, (D v)^2 / 4 < Q v (P v) := by
    by_contra! h
    have hc := hpositive (-1) (1 / 4) (fun v => by linarith [h v])
    linarith
  obtain ⟨v, hv⟩ := hex
  have hD : 0 < D v := by
    by_contra! hn
    have hzero : D v = 0 := le_antisymm hn (apply_nonneg D v)
    have hPzero : P v = 0 := by
      apply norm_le_zero_iff.mp
      simpa only [hzero, mul_zero] using hP v
    rw [hzero, hPzero, map_zero] at hv
    norm_num at hv
  let u := (D v)⁻¹ • v
  have htest' : D u = 1 := by
    dsimp [u]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le),
      inv_mul_cancel₀ hD.ne']
  have hpair' : (1 / 4 : ℝ) < Q u (P u) := by
    have he : Q u (P u) = Q v (P v) / (D v)^2 := by
      dsimp [u]
      simp only [map_smul, smul_apply, smul_eq_mul]
      field_simp [hD.ne']
    rw [he, lt_div_iff₀ (by positivity)]
    nlinarith
  exact ⟨u, htest', hpair', by simpa [htest'] using hP u, by simpa [htest'] using hQ u⟩

/-- Finite expectations give a concrete instance of moment positivity.
The weights may be any nonnegative weights on the finite sample. -/
theorem exists_normalized_outcome_of_finite_moments {Ω : Type*}
    (s : Finset Ω) (w : Ω → ℝ) (sample : Ω → V) (D : Seminorm ℝ V)
    (P : V →ₗ[ℝ] E) (Q : V →ₗ[ℝ] (E →L[ℝ] ℝ)) (A : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hP : ∀ v, ‖P v‖ ≤ A * D v) (hQ : ∀ v, ‖Q v‖ ≤ A * D v)
    (hpair : 1 / 4 ≤ ∑ i ∈ s, w i * Q (sample i) (P (sample i)))
    (htest : ∑ i ∈ s, w i * (D (sample i))^2 < 1) :
    ∃ v, D v = 1 ∧ 1 / 4 < Q v (P v) ∧ ‖P v‖ ≤ A ∧ ‖Q v‖ ≤ A := by
  refine exists_normalized_outcome_of_moments D P Q A _ _ hP hQ ?_ hpair htest
  intro a b hab
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i hi
  simpa only [mul_add, mul_left_comm] using mul_nonneg (hw i hi) (hab (sample i))

#print axioms exists_normalized_outcome_of_moments
#print axioms exists_normalized_outcome_of_finite_moments

end Maurey
