import Embeddings.Renorm
import Embeddings.Ball

/-!
# Reduction to a countable dense family

The displayed vectors of a dense sequence suffice. Rounding to this
sequence gives an approximate right inverse with a uniform additive error.
-/
noncomputable section
open Set TopologicalSpace
namespace Coarse

lemma perturbed_dist {A : Type*} [MetricSpace A] (x y a b : A)
    (hx : dist x a < 1) (hy : dist y b < 1) :
    5 * dist a b + 6 ≤ 5 * dist x y + 16 := by
  linarith [dist_triangle a x b, dist_triangle x y b, dist_comm x a]

variable {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma separable_model [SeparableSpace A] [CompleteSpace Z]
    (J : A → Z) (R : Z →ₗ[ℝ] A)
    (hR : ∀ z, ‖R z‖ ≤ ‖z‖) (hJ : ∀ x, R (J x) = x)
    (hb : ∀ x y, dist (J x) (J y) ≤ 5 * dist x y + 6) :
    ∃ V : Submodule ℝ Z, SeparableSpace V ∧ CompleteSpace V ∧
      ∃ T : V →L[ℝ] A, (∀ z, ‖T z‖ ≤ ‖z‖) ∧ ∃ f : A → Scaled T, ExactAtOne f := by
  let d := denseSeq A
  choose i hi using fun x => Metric.denseRange_iff.mp (denseRange_denseSeq A) x 1 one_pos
  let S := Submodule.span ℝ (range (J ∘ d))
  let V := S.topologicalClosure
  haveI hc : CompleteSpace V := span_complete (J ∘ d)
  let T : V →L[ℝ] A := (R.comp V.subtype).mkContinuous 1
    (fun z => by rw [one_mul]; exact hR z.val)
  refine ⟨V, span_sep (J ∘ d), hc, T, fun z => hR z.val, ?_⟩
  let q : A → V := fun x => ⟨J (d (i x)), S.le_topologicalClosure
    (Submodule.subset_span (mem_range_self (i x)))⟩
  apply exact_section T q
  · intro x
    change dist (R (J (d (i x)))) x < 1
    rw [hJ, dist_comm]
    exact hi x
  · intro x y
    exact (hb (d (i x)) (d (i y))).trans (perturbed_dist x y _ _ (hi x) (hi y))

end Coarse
