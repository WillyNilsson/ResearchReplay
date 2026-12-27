import Oscillation.Response
import Oscillation.Average

set_option synthInstance.maxSize 512
namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Filter

/-- An explicit witness that a centered maximal estimate with constant C fails.
The set E may be any measurable subset of the strict superlevel set. -/
def Failure {X : Type*} [MeasureSpace X] (C : ℝ)
    (test : (X → ℝ) → ℝ → X → Prop) : Prop :=
  ∃ (f : X → ℝ) (L : ℝ) (E : Set X),
    Measurable f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧ (∃ B, ∀ x, f x ≤ B) ∧
    0 < L ∧ MeasurableSet E ∧ volume E ≠ ⊤ ∧
    C * (∫ x, f x) < L * volume.real E ∧ ∀ x ∈ E, test f L x

def convTest {X : Type*} [MeasureSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (H : X → ℝ) (f : X → ℝ) (L : ℝ) (x : X) : Prop :=
  ∃ t : ℝ, 0 < t ∧ L < ∫ y, H y * f (x + t • y)

lemma scale_all {m : ℕ} (hm : 0 < m) (t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    {M R : ℝ} (hM : 0 < M) (hR : 1 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ i, t i * M ≤ D * (R - 1) := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have hr : 0 < R - 1 := by linarith
  refine ⟨t i * M / (R-1), div_pos (mul_pos (ht i) hM) hr, ?_⟩
  intro j
  rw [div_mul_cancel₀ _ hr.ne']
  exact mul_le_mul_of_nonneg_right (h _ (Finset.mem_univ _)) hM.le

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasureSpace V] [BorelSpace V] [IsAddHaarMeasure (volume : Measure V)]
  [FiniteDimensional ℝ V] {g : V → ℝ} (v : V →L[ℝ] ℝ)
  {m k : ℕ} {φ : ℝ → ℝ}

def event (d : Design φ m) (L D : ℝ) (w : Seeds m k) : Set (Domain V m k) :=
  ball 0 1 ∩ {x | ∃ i, 2 * L < score d.a (angles v d (D • x) i) (w i)}

omit [IsAddHaarMeasure (volume : Measure V)] in
lemma event_meas (d : Design φ m) (L D : ℝ) (w : Seeds m k) :
    MeasurableSet (event v d L D w) := by
  apply measurableSet_ball.inter
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_lt measurable_const
    (show Continuous (fun x ↦ score d.a (angles v d (D • x) i) (w i)) by
      unfold score angles wave linearPhase
      fun_prop).measurable

omit [MeasureSpace V] [BorelSpace V] [IsAddHaarMeasure (volume : Measure V)]
  [FiniteDimensional ℝ V] in
lemma event_mean (d : Design φ m) {L : ℝ} (hL : 1 < L)
    (hm : (1 - 1 / cost L)^m < 1 / 2)
    (hk : 4 * L ≤ (1 + d.a ^ 2 / 2) ^ k) (hk' : (1 + d.a ^ 2 / 2) ^ k ≤ 8 * L)
    (D : ℝ) (x : Domain V m k) (hx : x ∈ ball (0 : Domain V m k) 1) :
    1/2 ≤ mean (fun w ↦ (event v d L D w).indicator (1 : Domain V m k → ℝ) x) := by
  have hab : |d.a| ≤ 1 := by rw [abs_of_pos d.good.1]; exact d.good.2
  refine (hit_mean hL hab hm hk hk' (angles v d (D • x))).trans_eq (mean_congr ?_)
  intro w
  rw [hit_eq]
  simp [event, hx, Set.indicator]

def trial (d : Design φ m) (D R : ℝ) (w : Seeds m k) : Domain V m k → ℝ :=
  (ball 0 R).indicator (fun z ↦ field v d w (D • z))

lemma trial_int (d : Design φ m) (D R : ℝ) (w : Seeds m k) :
    Integrable (trial v d D R w) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  have hfin : volume (ball (0 : Domain V m k) R) < ⊤ := measure_ball_lt_top
  refine IntegrableOn.of_bound hfin ?_ (((2:ℝ)^k)^m) ?_
  · exact (show Continuous (fun z ↦ field v d w (D • z)) by fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun _ ↦ by
      unfold field
      rw [Real.norm_eq_abs, abs_of_nonneg (input_nonneg _ _ _)]
      exact input_bound _ _ _

omit [MeasureSpace V] [BorelSpace V] [IsAddHaarMeasure (volume : Measure V)]
  [FiniteDimensional ℝ V] in
lemma trial_mean (d : Design φ m) (D R : ℝ) (x : Domain V m k) :
    mean (fun w ↦ trial v d D R w x) = (ball 0 R).indicator (1 : Domain V m k → ℝ) x := by
  by_cases hx : x ∈ ball (0 : Domain V m k) R
  · simp only [trial, Set.indicator_of_mem hx, Pi.one_apply]
    exact input_mean _ _
  · simp [trial, hx]


lemma selection (d : Design φ m) {L C : ℝ} (hL : 1 < L) (hC : 0 < C) (hLC : 4*C < L)
    (hm : (1 - 1 / cost L)^m < 1 / 2)
    (hk : 4 * L ≤ (1 + d.a ^ 2 / 2) ^ k) (hk' : (1 + d.a ^ 2 / 2) ^ k ≤ 8 * L)
    (D R : ℝ) (hR : volume.real (ball (0 : Domain V m k) R) ≤
      2 * volume.real (ball (0 : Domain V m k) 1)) :
    ∃ w : Seeds m k, C * (∫ x, trial v d D R w x) < L * volume.real (event v d L D w) := by
  have hp : 0 < volume.real (ball (0 : Domain V m k) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  exact finite_average (trial_int v d D R) measurableSet_ball measurableSet_ball hp hR
    (event_meas v d L D) (fun _ _ h ↦ h.1) (trial_mean v d D R) (event_mean v d hL hm hk hk' D)
      hC hLC

lemma trial_failure (hg : Kernel g) (d : Design (projected g v) m) (hm0 : 0 < m)
    {L C : ℝ} (hL : 1 < L) (hC : 0 < C) (hLC : 4*C < L)
    (hm : (1 - 1 / cost L)^m < 1 / 2)
    (hk : 4 * L ≤ (1 + d.a ^ 2 / 2) ^ k) (hk' : (1 + d.a ^ 2 / 2) ^ k ≤ 8 * L) :
    Failure C (convTest (stacked m k g)) := by
  let B : ℝ := ((2:ℝ)^k)^m
  have hb : 0 < B := by unfold B; positivity
  have hL0 : 0 < L := by linarith
  obtain ⟨R,hR,hR'⟩ := buffer (Domain V m k)
  obtain ⟨M,hM,hM'⟩ := tail_small (stack_integrable hg m k) (div_pos hL0 hb)
  obtain ⟨D,hD,hgap⟩ := scale_all hm0 d.t d.pos hM hR
  obtain ⟨w,hw⟩ := selection v d hL hC hLC hm hk hk' D R hR'
  have hbnd (z : Domain V m k) : 0 ≤ field v d w z ∧ field v d w z ≤ B :=
    ⟨input_nonneg _ _ _, input_bound _ _ _⟩
  refine ⟨trial v d D R w, L, event v d L D w, ?_, trial_int v d D R w, ?_, ⟨B,?_⟩,
    hL0, event_meas v d L D w, ?_, hw, ?_⟩
  · exact (show Continuous (fun z ↦ field v d w (D • z)) by fun_prop).measurable.indicator
      measurableSet_ball
  · exact Set.indicator_nonneg (fun _ _ ↦ (hbnd _).1)
  · intro x
    unfold trial Set.indicator
    split
    · exact (hbnd _).2
    · exact hb.le
  · have hs : event v d L D w ⊆ ball (0 : Domain V m k) 1 := fun _ h ↦ h.1
    exact ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hs)
  · rintro x ⟨hx,i,hi⟩
    refine ⟨d.t i/D, div_pos (d.pos i) hD, ?_⟩
    have hu := restrict_loss (stack_integrable hg m k) (stack_nonneg hg m k)
      (field_continuous v d w) hbnd hD (d.pos i) (hgap i) hx
    rw [response v hg] at hu
    unfold trial
    linarith [(lt_div_iff₀ hb).mp hM']

/-- Dimension-free centered weak estimates for tensor powers obstruct a
sign change of any one-dimensional projected Fourier transform. -/
theorem tensor_failure (hg : Kernel g) {s : ℝ} (hs : 0 < s) (hneg : projected g v s < 0)
    {C : ℝ} (hC : 0 < C) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ Failure C (convTest (stacked m k g)) := by
  let L := 2+4*C
  have hL : 1 < L := by unfold L; linarith
  obtain ⟨m,hm0,hm⟩ := choose_times hL
  obtain ⟨d⟩ := design_exists (projected_continuous hg.int v)
    ((projected_zero g v).trans hg.mass)
    (fun s ↦ (projected_bound hg.int hg.pos v s).trans_eq hg.mass) hs hneg hm0
  obtain ⟨k,hk0,hk,hk'⟩ := choose_repeats hL d.good.1 d.good.2
  exact ⟨m,k,hm0,hk0,trial_failure v hg d hm0 hL hC (by unfold L; linarith) hm hk hk'⟩

end
end Oscillation

