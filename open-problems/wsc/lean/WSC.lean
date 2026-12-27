import WSC.Annulus

/-!
# Weak sequential completeness as a necessary condition

Both parts of Problem 6.4 in Kalton's 2007 paper. Neither space
requires a separability hypothesis.
-/
namespace WSC
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem kalton_6_4 [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    (∀ f : E → Y, Coarse f → SequentiallyComplete E) ∧
    (∀ f : UnitBall E → Y, IsUniformEmbedding f → SequentiallyComplete E) :=
  ⟨coarse (reflexive_control hY),uniform (reflexive_control hY)⟩

theorem stable_wsc [MetricSpace Y] (hY : Kalton.StableU (dist : Y → Y → ℝ)) :
    (∀ f : E → Y, Coarse f → SequentiallyComplete E) ∧
    (∀ f : UnitBall E → Y, IsUniformEmbedding f → SequentiallyComplete E) :=
  ⟨coarse (stable_control hY),uniform (stable_control hY)⟩

theorem reflexive_ratio (hn : ¬SequentiallyComplete E) :
    ∃ δ > 0, ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y) →
      ∀ (f : E → Y) (R ε r s : ℝ), 0 < R → 0 < ε →
         Small f R ε r → Large f R δ s → s ≤ 2*r := by
  obtain ⟨δ,hδ,ho⟩ := obstruction hn
  refine ⟨δ,hδ,?_⟩
  intro Z _ _ hY
  exact ho (reflexive_control hY)

end WSC

#print axioms WSC.kalton_6_4
#print axioms WSC.stable_wsc
#print axioms WSC.reflexive_ratio
#print axioms WSC.obstruction
#print axioms WSC.all_good
#print axioms WSC.adaptive
#print axioms WSC.escaping
#print axioms Kalton.diagonal_restriction
#print axioms Kalton.stable_metrization
#print axioms WSC.annulus
#print axioms WSC.sphere
