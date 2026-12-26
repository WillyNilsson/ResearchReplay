import Borel.Cube

/-!
# Comparing closed-cube and half-open-cube normalizations

Only invariance under the specified family of maps is required in
the external null-set input. The working group contains that family.
-/

open Set Function Bornology MeasureTheory
namespace BorelRepair

variable {d : ℕ}

/-- The external null-set assertion in exactly the closed-cube normalization.
For Lebesgue measure and a group containing the two rotation families, this
is the part of the cited Borel Ruziewicz theorem used by the argument. -/
def NullRigidity (S : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ν : Set (EuclideanSpace ℝ (Fin d)) → ℝ, ν (closedCube d) = 1 →
    (∀ E, IsBounded E → MeasurableSet E → 0 ≤ ν E) →
    (∀ E F, IsBounded E → IsBounded F → MeasurableSet E → MeasurableSet F →
      Disjoint E F → ν (E ∪ F) = ν E + ν F) →
    (∀ g ∈ S, ∀ E, IsBounded E → MeasurableSet E → ν (g '' E) = ν E) →
    ∀ N, IsBounded N → MeasurableSet N → μ N = 0 → ν N = 0

variable {G : Motions (EuclideanSpace ℝ (Fin d))}
  {S : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}

/-- The closed cube contains the half-open cube and has finite positive mass.
Rescale the hypothetical charge by this mass before invoking null rigidity. -/
theorem NullRigidity.noConcentration (rig : NullRigidity S μ)
    (inc : ∀ f ∈ S, G.allow f)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : MeasurableSet Y) (hn : μ Y = 0) :
    NoConcentration G Y (cube d) IsBounded := by
  rintro ⟨ν, hQ, hU, hp, ha, hi⟩
  have hc : 0 < ν (closedCube d) := by
    let D := closedCube d \ cube d
    have bd : IsBounded D := (isBounded_closedCube d).subset diff_subset
    have md : MeasurableSet D := (measurableSet_closedCube d).diff (measurableSet_cube d)
    have full : cube d ∪ D = closedCube d := by
      ext x
      by_cases hx : x ∈ cube d
      · simp [hx, cube_sub d hx]
      · simp [D, hx]
    have h := ha (cube d) D (isBounded_cube d) bd (measurableSet_cube d) md
      (disjoint_left.mpr fun _ h h' => h'.2 h)
    rw [full, hQ] at h
    linarith [hp D bd md]
  let ρ := fun E => ν E / ν (closedCube d)
  have hz : ρ (Y ∩ cube d) = 0 := by
    refine rig ρ (div_self hc.ne') (fun E b m => div_nonneg (hp E b m) hc.le)
      ?_ ?_ _ ((isBounded_cube d).subset inter_subset_right)
      (hY.inter (measurableSet_cube d)) (measure_mono_null inter_subset_left hn)
    · intro E F b c m n hd
      simp only [ρ, ha E F b c m n hd, add_div]
    · intro g hg E b m
      simp only [ρ, hi g (inc g hg) E b m]
  exact (div_pos (show 0 < ν (Y ∩ cube d) by rw [hU]; exact zero_lt_one) hc).ne' hz

end BorelRepair
#print axioms BorelRepair.NullRigidity.noConcentration
