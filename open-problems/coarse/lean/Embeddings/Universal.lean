import Embeddings.Main
import Embeddings.Cantor

/-!
# A single universal target with no uniform embedding of the source ball
-/
noncomputable section
open TopologicalSpace
namespace Coarse
universe u

def ExactAbove {P Q : Type*} [MetricSpace P] [MetricSpace Q] (t : ℝ) (f : P → Q) : Prop :=
  Continuous f ∧ ∀ x y, dist x y ≤ dist (f x) (f y) ∧
    (t ≤ dist x y → dist (f x) (f y) = dist x y) ∧
    (dist x y < t → dist (f x) (f y) < t)

lemma ExactAtOne.rescale {P A Y : Type*} [MetricSpace P]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : A → Y}
    (hj : ExactAtOne j) {i : P → A} (hi : Isometry i)
    (t : ℝ) (ht : 0 < t) :
    ∃ f : P → Y, ExactAbove t f := by
  let g (x : P) := t⁻¹ • i x
  have hc : Continuous g := continuous_const.smul hi.continuous
  have he (x y : P) : dist (g x) (g y) = dist x y / t := by
    unfold g
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, hi.dist_eq, div_eq_inv_mul]
  let f (x : P) := t • j (g x)
  refine ⟨f, continuous_const.smul (hj.1.comp hc), fun x y => ?_⟩
  have hd : dist (f x) (f y) = t * dist (j (g x)) (j (g y)) := by
    unfold f
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm]
  obtain ⟨h₁,h₂,h₃⟩ := hj.2 (g x) (g y)
  rw [he] at h₁ h₂ h₃
  rw [hd]
  refine ⟨(div_le_iff₀' ht).mp h₁, fun hh => ?_, fun hh => ?_⟩
  · rw [h₂ ((one_le_div ht).2 hh), mul_div_cancel₀ _ ht.ne']
  · exact mul_lt_of_lt_one_right ht (h₃ ((div_lt_one ht).2 hh))

/-- One separable target for every separable metric source. The threshold t
can be chosen independently for each embedding. This target excludes
a uniform embedding of the closed unit ball of X. -/
theorem one_target :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      CompleteSpace Y ∧ SeparableSpace Y ∧
      (∀ (M : Type u) [MetricSpace M] [SeparableSpace M] (t : ℝ), 0 < t →
        ∃ j : M → Y, ExactAbove t j) ∧
      (∀ f : X → Y, ¬ IsUniformEmbedding f) ∧
      (∀ f : B → Y, ¬ IsUniformEmbedding f) ∧ Collapses Y := by
  obtain ⟨Z, hz, hr, hc, hs, ⟨j,hj⟩, h⟩ := exact_target Universal
  refine ⟨Z, hz, hr, hc, hs, ?_, h.no_uniform, h.no_ball, h⟩
  intro M hm hs t ht
  obtain ⟨i,hi⟩ := cantor_embedding M
  exact hj.rescale hi t ht

end Coarse
