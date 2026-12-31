module

public import Nilsson.AffineStraight

/-!
The integral subgroup of path classes represented by straight curves
is saturated. This proof includes comparison with the class of any
closed input path, which need not be a sum of based loops.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

variable (A : L → AffineMap I s) (τ : Fin s → ℝ)

def HasCurve (p : Paths I) : Prop :=
  ∃ q : Paths I, q ∈ straight I ∧ DownCycle A τ q ∧ q - p ∈ pathRelations A τ

def HasShortCurve (p : Paths I) : Prop :=
  ∃ q : Paths I, ShortChain τ q ∧ DownCycle A τ q ∧ q - p ∈ pathRelations A τ

theorem short_to_curve {p : Paths I} (hp : HasShortCurve A τ p) : HasCurve A τ p :=
  let ⟨q,hq,hc,he⟩ := hp
  ⟨q,short_straight τ hq,hc,he⟩

theorem curve_to_lift (hτ : LinearIndependent ℚ τ) {p : Paths I} {d : L → I → ℤ}
    (hc : cycleCondition A d) (he : p - based A τ d ∈ pathRelations A τ)
    (hp : HasCurve A τ p) : Liftable A d := by
  obtain ⟨q,hq,_,h⟩ := hp
  apply straight_lift A τ hτ hq
  apply (represents_iff A τ hc q).mpr
  simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h he

theorem lift_to_short (hτ : LinearIndependent ℚ τ) {p : Paths I} {d : L → I → ℤ}
    (he : p - based A τ d ∈ pathRelations A τ) (hd : Liftable A d) : HasShortCurve A τ p := by
  obtain ⟨q,hq,h⟩ := short_of_lift A τ hτ hd
  refine ⟨q,hq,represents_closed A τ h,?_⟩
  have he' := (represents_iff A τ (represents_cycle A τ h) q).mp h
  simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ he' he

theorem short_reduction (hτ : LinearIndependent ℚ τ) {p : Paths I} (hp : DownCycle A τ p) :
    HasCurve A τ p ↔ HasShortCurve A τ p := by
  obtain ⟨d,hc,he⟩ := (based_reduction A τ p).mp hp
  exact ⟨fun h => lift_to_short A τ hτ he (curve_to_lift A τ hτ hc he h),short_to_curve A τ⟩

theorem curve_class_criterion {K : Type*} (B : Faces A K) (hτ : LinearIndependent ℚ τ)
    {p : Paths I} {d : L → I → ℤ}
    (hc : cycleCondition A d) (he : p - based A τ d ∈ pathRelations A τ) :
    HasCurve A τ p ↔ HomologyLift B d := by
  rw [adjust_boundary]
  exact ⟨curve_to_lift A τ hτ hc he,fun hd => short_to_curve A τ (lift_to_short A τ hτ he hd)⟩

theorem curve_multiple {p : Paths I} (hp : HasCurve A τ p) (z : ℤ) :
    HasCurve A τ (z • p) := by
  obtain ⟨q,hq,hc,he⟩ := hp
  exact ⟨z • q,Submodule.smul_mem _ _ hq,downCycle_smul A τ hc z,by
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ he⟩

theorem curve_saturated (hτ : LinearIndependent ℚ τ) {p : Paths I} (hp : DownCycle A τ p)
    (z : ℤ) (hz : z ≠ 0) : HasCurve A τ (z • p) ↔ HasCurve A τ p := by
  refine ⟨?_,fun h => curve_multiple A τ h z⟩
  intro h
  obtain ⟨d,hc,he⟩ := (based_reduction A τ p).mp hp
  apply short_to_curve A τ
  apply lift_to_short A τ hτ he
  rw [← balance_iff,← balance_saturated A d z hz,balance_iff]
  apply curve_to_lift A τ hτ (cycle_smul A hc z) _ h
  rw [based_smul,← smul_sub]
  exact Submodule.smul_mem _ _ he

theorem curve_torsion (hτ : LinearIndependent ℚ τ) {p : Paths I} (hp : DownCycle A τ p)
    (z : ℤ) (hz : z ≠ 0) (ht : z • p ∈ pathRelations A τ) : HasShortCurve A τ p := by
  rw [← short_reduction A τ hτ hp,← curve_saturated A τ hτ hp z hz]
  refine ⟨0,Submodule.zero_mem _,?_,?_⟩
  · exact ⟨0,by simp⟩
  rw [zero_sub]
  exact Submodule.neg_mem _ ht

end Nilsson.Affine.Edge
