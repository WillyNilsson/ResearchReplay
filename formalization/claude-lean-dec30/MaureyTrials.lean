import MaureyDistortion
import MaureyMoments

namespace Maurey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Data from a fixed first list. The dimension is local to the trial.
The two means are subject to positivity on the span of the two statistics. -/
structure MomentTrial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℝ) where
  dimension : ℕ
  test : Seminorm ℝ (Fin dimension → ℝ)
  primal : (Fin dimension → ℝ) →ₗ[ℝ] E
  dual : (Fin dimension → ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ)
  primal_le : ∀ v, ‖primal v‖ ≤ A * test v
  dual_le : ∀ v, ‖dual v‖ ≤ A * test v
  pairMean : ℝ
  testSecond : ℝ
  positive : ∀ a b : ℝ,
    (∀ v, 0 ≤ a * dual v (primal v) + b * (test v)^2) →
    0 ≤ a * pairMean + b * testSecond
  pairMean_ge : 1 / 4 ≤ pairMean
  testSecond_lt : testSecond < 1

def MomentTrial.Passing {A : ℝ} (t : MomentTrial E A) (v : Fin t.dimension → ℝ) : Prop :=
  t.test v = 1 ∧ 1 / 4 < t.dual v (t.primal v)

theorem MomentTrial.exists_passing {A : ℝ} (t : MomentTrial E A) : ∃ v, t.Passing v := by
  obtain ⟨v, htest, hpair, _, _⟩ :=
    exists_normalized_outcome_of_moments t.test t.primal t.dual A t.pairMean t.testSecond
      t.primal_le t.dual_le t.positive t.pairMean_ge t.testSecond_lt
  exact ⟨v, htest, hpair⟩

/-- Global simultaneous tests on trials. To apply the family in a subspace,
one only needs a trial whose primal map takes values in that subspace.
Existence of a passing coefficient vector is deduced from the moments. -/
structure TrialSystem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  bound : ℝ
  one_le_bound : 1 ≤ bound
  trials : ℕ → Set (MomentTrial E bound)
  cross_pairing : ∀ i j, i ≠ j → ∀ s ∈ trials i, ∀ t ∈ trials j,
    ∀ v, s.Passing v → ∀ w, t.Passing w → |t.dual w (s.primal v)| ≤ rate (min i j) / 8
  in_subspace : ∀ i (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
    ∃ t ∈ trials i, ∀ v, t.primal v ∈ M

/-- Collect passing outcomes globally, independently of the subspace that
will later be queried for witnesses. -/
def TrialSystem.simultaneousTests (T : TrialSystem E) : SimultaneousTests E where
  bound := T.bound
  one_le_bound := T.one_le_bound
  pairs i := {p | ∃ t ∈ T.trials i, ∃ v, t.Passing v ∧ p = (t.primal v, t.dual v)}
  bounded := by
    rintro i p ⟨t, _, v, hv, rfl⟩
    exact ⟨by simpa only [hv.1, mul_one] using t.primal_le v,
      by simpa only [hv.1, mul_one] using t.dual_le v⟩
  self_pairing := by
    rintro i p ⟨t, _, v, hv, rfl⟩
    exact hv.2
  cross_pairing := by
    rintro i j hij p ⟨s, hs, v, hv, rfl⟩ q ⟨t, ht, w, hw, rfl⟩
    exact T.cross_pairing i j hij s hs t ht v hv w hw
  in_subspace := by
    intro i M hM
    obtain ⟨t, ht, hM'⟩ := T.in_subspace i M hM
    obtain ⟨v, hv⟩ := t.exists_passing
    exact ⟨(t.primal v, t.dual v), ⟨t, ht, v, hv, rfl⟩, hM' v⟩

/-- Section 8.4's one-vector conclusion starting from the simultaneous
comparison of trials and the first/second moment estimates. -/
theorem TrialSystem.arbitraryDistortion (T : TrialSystem E) : ArbitrarilyDistortable E :=
  T.simultaneousTests.arbitraryDistortion

#print axioms TrialSystem.arbitraryDistortion

end Maurey
