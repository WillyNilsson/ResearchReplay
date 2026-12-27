import Embeddings.Target

/-!
# Kalton's question about coarse and uniform embeddability

A direct negative answer for separable real Banach spaces. The coarse
embedding is continuous, expansive, and preserves every distance at least
one. The upper bound has additive error at most one. On the other hand
even the closed unit ball need not embed uniformly.
-/
noncomputable section
open TopologicalSpace
namespace Coarse

/-- The two large-scale control conditions in the metric definition. -/
def IsCoarse {P Q : Type*} [MetricSpace P] [MetricSpace Q] (f : P → Q) : Prop :=
  (∀ R > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x y, dist x y ≤ R → dist (f x) (f y) ≤ M) ∧
  (∀ M > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x y, R ≤ dist x y → M ≤ dist (f x) (f y))

lemma ExactAtOne.bounds {P Q : Type*} [MetricSpace P] [MetricSpace Q]
    {f : P → Q} (h : ExactAtOne f) (x y : P) :
    dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ dist x y + 1 := by
  refine ⟨(h.2 x y).1, ?_⟩
  rcases le_or_gt 1 (dist x y) with hd | hd
  · rw [(h.2 x y).2.1 hd]
    linarith
  · exact ((h.2 x y).2.2 hd).le.trans (le_add_of_nonneg_left dist_nonneg)

lemma ExactAtOne.coarse {P Q : Type*} [MetricSpace P] [MetricSpace Q]
    {f : P → Q} (h : ExactAtOne f) : IsCoarse f := by
  constructor
  · exact fun R hR => ⟨R+1, by positivity, fun x y hxy =>
      (h.bounds x y).2.trans (add_le_add_left hxy _)⟩
  · exact fun M hM => ⟨M, hM, fun x y hxy => hxy.trans (h.bounds x y).1⟩

variable {Y : Type*} [NormedAddCommGroup Y]

lemma Collapses.no_ball (h : Collapses Y) (f : B → Y) : ¬ IsUniformEmbedding f := by
  intro hf
  obtain ⟨_, _, hi⟩ :=
    (Metric.uniformity_basis_dist.isUniformEmbedding_iff' Metric.uniformity_basis_dist).mp hf
  obtain ⟨ε, hε, hu⟩ := hi 1 one_pos
  obtain ⟨x, y, hxy, hc⟩ := h f hf.isUniformInducing.uniformContinuous ε hε
  have hd : dist x y < 1 := hu x y hc
  linarith

lemma Collapses.no_uniform (h : Collapses Y) (f : X → Y) : ¬ IsUniformEmbedding f := by
  intro hf
  exact h.no_ball _ (hf.comp isUniformEmbedding_subtype_val)

lemma Collapses.all_radii (h : Collapses Y) (f : X → Y) (hf : UniformContinuous f)
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ x y : X, dist x y = a ∧ dist (f x) (f y) < ε := by
  let g : B → X := fun x => (a/2) • x.val
  have hd (x y : B) : dist (g x) (g y) = a / 2 * dist x y := by
    rw [Subtype.dist_eq x y, dist_eq_norm, dist_eq_norm]
    unfold g
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hg : UniformContinuous g := by
    rw [Metric.uniformContinuous_iff]
    refine fun b hb => ⟨b / (a/2), by positivity, fun x y hxy => ?_⟩
    rw [hd]
    exact (lt_div_iff₀' (by positivity : 0 < a/2)).mp hxy
  obtain ⟨x, y, hxy, hc⟩ := h (f ∘ g) (hf.comp hg) ε hε
  exact ⟨g x, g y, by rw [hd, hxy]; ring, hc⟩

/-- Baudier–Lancien Problem 1 and Rosendal Questions 1 and 18.
The stronger diameter statement also answers the first part of Braga's
Problem 5.3 about uniform embeddings of balls. -/
theorem kalton :
    ∃ (E Y : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      CompleteSpace E ∧ SeparableSpace E ∧ CompleteSpace Y ∧ SeparableSpace Y ∧
      (∃ j : E → Y, ExactAtOne j ∧ IsCoarse j) ∧
      (∀ f : E → Y, ¬ IsUniformEmbedding f) ∧
      (∀ f : UnitBall E → Y, ¬ IsUniformEmbedding f) ∧
      (∀ f : UnitBall E → Y, UniformContinuous f → ∀ ε > (0 : ℝ),
        ∃ x y, dist x y = 2 ∧ dist (f x) (f y) < ε) ∧
      (∀ f : E → Y, UniformContinuous f → ∀ a ε : ℝ, 0 < a → 0 < ε →
        ∃ x y, dist x y = a ∧ dist (f x) (f y) < ε) := by
  obtain ⟨Z, hz, hr, hc, hs, ⟨j,hj⟩, h⟩ := exact_target X
  exact ⟨X, Z, inferInstance, inferInstance, hz, hr, inferInstance, inferInstance, hc, hs,
    ⟨j, hj, hj.coarse⟩, h.no_uniform, h.no_ball, h, h.all_radii⟩

end Coarse
