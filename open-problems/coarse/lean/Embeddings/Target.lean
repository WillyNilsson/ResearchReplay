import Embeddings.Dense
import Embeddings.Display
import Embeddings.Sums

/-!
# Continuous embeddings isometric outside a fixed radius

For every separable real Banach space A there is a separable real Banach
space Y and a continuous expansive embedding A → Y that preserves all
distances at least one exactly. At the same time every uniformly continuous
map from the source ball B into Y collapses the diameter.
-/
noncomputable section
open Set TopologicalSpace
namespace Coarse
universe u

def Collapses (Y : Type*) [NormedAddCommGroup Y] : Prop :=
  ∀ f : B → Y, UniformContinuous f → ∀ ε > (0 : ℝ),
    ∃ x y : B, dist x y = 2 ∧ dist (f x) (f y) < ε

lemma collapse_sum (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] :
    Collapses (Sum A) := by
  intro f hf ε hε
  exact sum_collapse hf (first (A := A)) first_uc first_lower hε

lemma collapse_scaled {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (h : Collapses Z) (V : Submodule ℝ Z) (T : V →L[ℝ] A)
    (hT : ∀ z, ‖T z‖ ≤ ‖z‖) : Collapses (Scaled T) := by
  intro f hf ε hε
  let g : B → Z := fun x => (proj T (f x)).val
  have hg : UniformContinuous g :=
    uniformContinuous_subtype_val.comp ((proj_uc T).comp hf)
  obtain ⟨x, y, hxy, hd⟩ := h g hg (ε/256) (by positivity)
  have he : dist (proj T (f x)) (proj T (f y)) < ε / 256 := hd
  refine ⟨x, y, hxy, (proj_lower T hT (f x) (f y)).trans_lt ?_⟩
  linarith

lemma abstract_target (A Z : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [SeparableSpace A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hZ : Collapses Z) (J : A → Z) (R : Z →ₗ[ℝ] A)
    (hR : ∀ z, ‖R z‖ ≤ ‖z‖) (hJ : ∀ x, R (J x) = x)
    (hb : ∀ x y, dist (J x) (J y) ≤ 5 * dist x y + 6) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      CompleteSpace Y ∧ SeparableSpace Y ∧
        (∃ j : A → Y, ExactAtOne j) ∧ Collapses Y := by
  obtain ⟨V, hvs, hvc, T, hT, j, hj⟩ :=
    separable_model J R hR hJ hb
  haveI : CompleteSpace V := hvc
  haveI : SeparableSpace V := hvs
  exact ⟨Scaled T, inferInstance, inferInstance, inferInstance, inferInstance, ⟨j, hj⟩,
    collapse_scaled hZ V T hT⟩

theorem exact_target (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [SeparableSpace A] :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      CompleteSpace Y ∧ SeparableSpace Y ∧
        (∃ j : A → Y, ExactAtOne j) ∧ Collapses Y := by
  exact abstract_target A (Sum A) (collapse_sum A) display read read_le read_display display_upper

end Coarse
