import Embeddings.Smooth

/-!
# Summing the corrections

At each stage the residual has norm at most two. The sum of the correction
weights is one, and their images telescope to the first approximation error.
-/
noncomputable section
open Set Filter Topology
namespace Coarse

variable {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : Z →L[ℝ] A} {q : A → Z}

lemma term_id (T : Z →L[ℝ] A) (q : A → Z) (x : A) (n : ℕ) :
    T (term T q n x) = weight n • residual T q n x -
      weight (n+1) • residual T q (n+1) x := by
  have he : weight (n+1) * 2 = weight n := by
    rw [weight, weight, pow_succ _ (n+1)]
    ring
  rw [term, map_smul, residual, smul_smul, he,
    smul_sub, sub_sub_cancel]

lemma term_telescope (T : Z →L[ℝ] A) (q : A → Z) (x : A) (n : ℕ) :
    ∑ i ∈ Finset.range n, T (term T q i x)
      = x - T (q x) - weight n • residual T q n x := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, residual, smul_smul, weight]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, term_id]
    abel

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

lemma scaled_residual_zero (h : ∀ x, dist (T (q x)) x ≤ 1) (x : A) :
    Tendsto (fun n => weight n • residual T q n x) atTop (𝓝 0) := by
  have hu : Tendsto weight atTop (𝓝 0) :=
    weight_sum.summable.tendsto_atTop_zero
  have hv : Tendsto (fun n => weight n * 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using hu.mul_const 2
  apply squeeze_zero_norm _ hv
  intro n
  rw [norm_smul, Real.norm_of_nonneg (weight_nonneg _)]
  exact mul_le_mul_of_nonneg_left (residual_le h n x) (weight_nonneg _)

lemma term_value (h : ∀ x, dist (T (q x)) x ≤ 1) (x : A)
    (hs : Summable (fun n => term T q n x)) :
    T (∑' n, term T q n x) = x - T (q x) := by
  have hh : HasSum (fun n => T (term T q n x)) (T (∑' n, term T q n x)) :=
    hs.hasSum.map T T.continuous
  apply hh.unique
  rw [hh.summable.hasSum_iff_tendsto_nat]
  simp only [term_telescope]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := x - T (q x))).sub (scaled_residual_zero h x)

lemma term_diff (h : ∀ x, dist (T (q x)) x ≤ 1)
    (hb : ∀ x y, dist (q x) (q y) ≤ 5 * dist x y + 58) (n : ℕ) (x y : A) :
    ‖term T q n x - term T q n y‖ ≤ weight n * 78 := by
  rw [term, term, ← smul_sub, norm_smul, Real.norm_of_nonneg (weight_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
  rw [← dist_eq_norm]
  apply (hb _ _).trans
  rw [dist_eq_norm]
  linarith [norm_sub_le (residual T q n x) (residual T q n y),
    residual_le h n x, residual_le h n y]

lemma continuous_section [CompleteSpace Z] (T : Z →L[ℝ] A) (f : A → Z)
    (hf : ∀ x, dist (T (f x)) x < 1)
    (hb : ∀ x y, dist (f x) (f y) ≤ 5 * dist x y + 16) :
    ∃ r : A → Z, Continuous r ∧ (∀ x, T (r x) = x) ∧
        ∀ x y, dist (r x) (r y) ≤ 5 * dist x y + 136 := by
  obtain ⟨q, hq, h, hq'⟩ := smooth T f hf hb
  have hu := weight_sum.summable.mul_right (68 + ‖q 0‖)
  have hc : Continuous (fun x => ∑' n, term T q n x) :=
    continuous_tsum (fun n => continuous_const.smul (hq.comp (residual_cont hq T n)))
      hu (term_le h hq')
  have hs (x : A) : Summable (fun n => term T q n x) :=
    hu.of_norm_bounded (fun n => term_le h hq' n x)
  refine ⟨fun x => q x + ∑' n, term T q n x, hq.add hc, fun x => ?_, fun x y => ?_⟩
  · rw [map_add, term_value h x (hs x), add_sub_cancel]
  · have hd := ((hs x).hasSum.sub (hs y).hasSum).norm_le_of_bounded
      (weight_sum.mul_right 78) (fun n => term_diff h hq' n x y)
    rw [dist_eq_norm, add_sub_add_comm]
    apply (norm_add_le _ _).trans
    rw [← dist_eq_norm]
    linarith [hq' x y]

end Coarse
