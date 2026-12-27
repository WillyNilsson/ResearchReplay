import Embeddings.Tests
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-!
# One separable Banach space isometrically containing every separable metric space
-/
noncomputable section
open Set Topology TopologicalSpace
namespace Coarse

abbrev Universal := C(ℕ → Bool, ℝ)

theorem cantor_embedding (M : Type*) [MetricSpace M] [SeparableSpace M] :
    ∃ i : M → Universal, Isometry i := by
  rcases isEmpty_or_nonempty M with he | ⟨o⟩
  · exact ⟨fun _ => 0, Isometry.of_dist_eq (fun x => isEmptyElim x)⟩
  obtain ⟨o⟩ := o
  letI := metrizableSpaceMetric (tests (M := M) o)
  obtain ⟨p,hp,hs⟩ := exists_nat_bool_continuous_surjective_of_compact (tests o)
  let i : M → Universal := fun x => ⟨fun t => (p t).val x,
    (continuous_apply x).comp (continuous_subtype_val.comp hp)⟩
  refine ⟨i, Isometry.of_dist_eq fun x y => le_antisymm ?_ ?_⟩
  · exact (ContinuousMap.dist_le dist_nonneg).mpr (fun t => (p t).property.2 x y)
  · obtain ⟨t, ht⟩ := hs (distance_test o y)
    have h := ContinuousMap.dist_apply_le_dist (f := i x) (g := i y) t
    change dist ((p t).val x) ((p t).val y) ≤ _ at h
    rw [ht] at h
    change dist (dist x y - dist o y) (dist y y - dist o y) ≤ _ at h
    rw [Real.dist_eq, sub_sub_sub_cancel_right, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
    exact h

end Coarse
