import Embeddings.Base
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

/-!
# A compact metrizable family of distance tests

The anchored real-valued contractions on a separable metric space form a
compact, metrizable space in the pointwise topology.
-/
noncomputable section
open Set Topology TopologicalSpace
namespace Coarse

variable {M : Type*} [MetricSpace M]

def tests (o : M) : Set (M → ℝ) :=
  {u | u o = 0 ∧ ∀ x y, dist (u x) (u y) ≤ dist x y}

lemma tests_closed (o : M) : IsClosed (tests o) := by
  have he : tests o = {u : M → ℝ | u o = 0} ∩
      ⋂ x : M, ⋂ y : M, {u : M → ℝ | dist (u x) (u y) ≤ dist x y} := by
    ext u
    simp only [tests, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [he]
  refine IsClosed.inter (isClosed_eq (continuous_apply o) continuous_const) ?_
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const

instance tests_compact (o : M) : CompactSpace (tests o) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_pi_infinite (fun x : M => isCompact_closedBall (0 : ℝ) (dist x o))).of_isClosed_subset
    (tests_closed o)
  intro u hu x
  exact Metric.mem_closedBall.mpr (hu.1 ▸ hu.2 x o)

instance tests_nonempty (o : M) : Nonempty (tests o) :=
  ⟨⟨fun _ => 0, rfl, fun _ _ => by simp⟩⟩

lemma test_cont {o : M} (u : tests o) : Continuous u.val := by
  have h : LipschitzWith 1 u.val :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using u.property.2 x y
  exact h.continuous

instance tests_metrizable [SeparableSpace M] (o : M) : MetrizableSpace (tests o) := by
  haveI : Nonempty M := ⟨o⟩
  let r : tests o → ℕ → ℝ := fun u => u.val ∘ denseSeq M
  have hc : Continuous r := continuous_pi fun i =>
    (continuous_apply (denseSeq M i)).comp continuous_subtype_val
  have hi : Function.Injective r := fun u v huv => Subtype.ext
    ((denseRange_denseSeq M).equalizer (test_cont u) (test_cont v) huv)
  exact (hc.isClosedEmbedding hi).isEmbedding.metrizableSpace

def distance_test (o z : M) : tests o :=
  ⟨fun x => dist x z - dist o z, sub_self _, fun x y => by
    rw [Real.dist_eq, sub_sub_sub_cancel_right]
    exact abs_dist_sub_le x y z⟩

end Coarse
