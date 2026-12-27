import Layers.Distortion
import Layers.Obstruction
import Layers.Optimal

/-!
# Negative answer to Baudier and Lancien, Problem 33

The metric, concentration property, obstruction and optimal constant are
proved in this package, including restriction to a separable subspace
when the target has arbitrary density.
-/
namespace Layers

theorem separated_points {x y : Vertex} (h : x ≠ y) : 1 ≤ dist x y := by
  rw [dist_eq]
  have hn : gap x.val y.val ≠ 0 := fun e ↦ h (Subtype.ext ((fits_gap x.val y.val).zero e))
  exact_mod_cast (show 1 ≤ gap x.val y.val by omega)

theorem counterexample :
    Countable Vertex ∧ (∀ x y : Vertex, x ≠ y → 1 ≤ dist x y) ∧
    HasQ Vertex 1 ∧ (∀ C, HasQ Vertex C → 1 ≤ C) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E],
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) →
        ∀ f : Vertex → E, ¬CoarseEmbedding f) ∧
    (∀ (Y : Type*) [MetricSpace Y], Kalton.StableU (dist : Y → Y → ℝ) →
        ∀ f : Vertex → Y, ¬CoarseEmbedding f) :=
  ⟨inferInstance, fun _ _ h ↦ separated_points h, propertyQ, fun _ h ↦ sharp_Q h,
    fun _ _ _ h ↦ no_reflexive h, fun _ _ h ↦ no_stable h⟩

end Layers

#print axioms Layers.counterexample
#print axioms Layers.propertyQ
#print axioms Layers.sharp_Q
#print axioms Layers.no_reflexive
#print axioms Layers.no_stable
#print axioms Layers.reflexive_bound
#print axioms Layers.small_far
#print axioms Layers.gap_triangle
#print axioms Kalton.countable_restriction
#print axioms Kalton.stable_metrization
#print axioms Layers.reflexive_level
#print axioms Layers.stable_level
#print axioms Layers.reflexive_cost
#print axioms Layers.stable_cost
#print axioms Layers.reflexive_attained
#print axioms Layers.stable_attained
#print axioms Layers.UnitBand.realize
#print axioms Layers.rigidity
