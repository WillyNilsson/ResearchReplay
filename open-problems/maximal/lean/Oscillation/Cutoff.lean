import Oscillation.Analysis

namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X]
  [IsAddHaarMeasure (volume : Measure X)] [FiniteDimensional ℝ X]

lemma buffer (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X]
    [IsAddHaarMeasure (volume : Measure X)] [FiniteDimensional ℝ X] :
    ∃ R : ℝ, 1 < R ∧ volume.real (ball (0 : X) R) ≤
      2 * volume.real (ball (0 : X) 1) := by
  let d := Module.finrank ℝ X
  have he : ∀ᶠ r : ℝ in 𝓝[>] 1, r^d < 2 := by
    have hc : Continuous (fun r : ℝ ↦ r^d) := by fun_prop
    exact (hc.continuousWithinAt (x := 1) (s := Set.Ioi 1)).eventually
      (gt_mem_nhds (by simp))
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  obtain ⟨R,hR,hR'⟩ := (hr.and he).exists
  change 1 < R at hR
  have hR0 : 0 < R := by linarith
  refine ⟨R,hR,?_⟩
  rw [real_def, real_def, addHaar_ball_of_pos volume (0 : X) hR0, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_mul_of_nonneg_right hR'.le ENNReal.toReal_nonneg

omit [NormedSpace ℝ X] [IsAddHaarMeasure (volume : Measure X)] [FiniteDimensional ℝ X] in
lemma tail_small {H : X → ℝ} (hi : Integrable H) {L : ℝ} (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ (∫ y in (ball (0 : X) M)ᶜ, H y) < L := by
  let S : ℝ → Set X := fun M ↦ (ball 0 M)ᶜ
  have hempty : (⋂ M, S M) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact (Set.mem_iInter.mp hx (dist x 0 + 1)) (mem_ball.mpr (by linarith))
  have ht := tendsto_setIntegral_of_antitone
    (μ := volume) (s := S) (fun _ ↦ measurableSet_ball.compl)
    (fun _ _ h ↦ Set.compl_subset_compl.mpr (ball_subset_ball h))
    ⟨1, hi.integrableOn⟩
  rw [hempty, setIntegral_empty] at ht
  exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hL))).exists

omit [IsAddHaarMeasure (volume : Measure X)] [FiniteDimensional ℝ X] in
lemma restrict_loss {H F : X → ℝ} (hH : Integrable H) (hpos : ∀ y, 0 ≤ H y)
    (hf : Continuous F) {B : ℝ} (hb : ∀ x, 0 ≤ F x ∧ F x ≤ B)
    {M R D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (hgap : t * M ≤ D * (R - 1)) {x : X} (hx : x ∈ ball (0 : X) 1) :
    (∫ y, H y * F (D • x + t • y)) ≤
      (∫ y, H y * (ball (0 : X) R).indicator (fun z ↦ F (D • z)) (x + (t/D) • y))
      + (∫ y in (ball (0 : X) M)ᶜ, H y) * B := by
  let A (y : X) := x + (t/D) • y
  let G := (ball (0 : X) R).indicator (fun z ↦ F (D • z))
  have hca : Continuous A := by unfold A; fun_prop
  have hcg : Measurable G :=
    (show Continuous (fun z ↦ F (D • z)) by fun_prop).measurable.indicator measurableSet_ball
  have hbg (z : X) : ‖G z‖ ≤ B := by
    simp only [G, Set.indicator, Real.norm_eq_abs]
    split
    · exact (abs_of_nonneg (hb _).1).le.trans (hb _).2
    · simpa using le_trans (hb z).1 (hb z).2
  have hi : Integrable (fun y ↦ H y * F (D • x + t • y)) := by
    apply hH.mul_bdd (c := B)
    · exact (show Continuous (fun y ↦ F (D • x + t • y)) by fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
        exact (hb _).2
  have hj : Integrable (fun y ↦ H y * G (A y)) := hH.mul_bdd
    (hcg.comp hca.measurable).aestronglyMeasurable (Eventually.of_forall fun _ ↦ hbg _)
  have hk := (hH.indicator (measurableSet_ball (x := (0 : X)) (ε := M)).compl).mul_const B
  rw [← integral_indicator measurableSet_ball.compl, ← integral_mul_const, ← integral_add hj hk]
  apply integral_mono hi (hj.add hk)
  intro y
  have he : D • A y = D • x + t • y := by
    simp only [A, smul_add, smul_smul, mul_div_cancel₀ _ hD.ne']
  by_cases hy : y ∈ ball (0 : X) M
  · have hA : A y ∈ ball (0 : X) R := by
      rw [mem_ball, dist_zero_right]
      apply lt_of_le_of_lt (norm_add_le _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht hD)]
      rw [mem_ball, dist_zero_right] at hx hy
      have hh : t / D * ‖y‖ ≤ R - 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hD]
        nlinarith
      linarith
    change H y * F _ ≤ H y * G (A y) + ((ball (0 : X) M)ᶜ.indicator H) y * B
    simp [G, hA, he, hy]
  · have h0 : 0 ≤ G (A y) := Set.indicator_nonneg (fun _ _ ↦ (hb _).1) _
    change H y * F _ ≤ H y * G (A y) + ((ball (0 : X) M)ᶜ.indicator H) y * B
    rw [Set.indicator_of_mem (Set.mem_compl hy)]
    exact (mul_le_mul_of_nonneg_left (hb _).2 (hpos y)).trans
      (le_add_of_nonneg_left (mul_nonneg (hpos y) h0))

end
end Oscillation

