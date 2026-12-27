import Embeddings.Base

/-!
# Separable closed spans and boundedness on balls
-/
noncomputable section
open Filter Topology TopologicalSpace Set
namespace Coarse

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]

/-- The closed real span of a countable family is separable. -/
lemma span_sep {I : Type*} [Countable I] (v : I → E) :
    SeparableSpace (Submodule.span ℝ (range v)).topologicalClosure := by
  have hs : IsSeparable (Submodule.span ℝ (range v) : Set E) :=
    (countable_range v).isSeparable.span
  exact hs.closure.separableSpace

lemma span_complete [CompleteSpace E] {I : Type*} (v : I → E) :
    CompleteSpace (Submodule.span ℝ (range v)).topologicalClosure :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

abbrev UnitBall (E : Type*) [NormedAddCommGroup E] := {x : E // ‖x‖ ≤ 1}

def center (E : Type*) [NormedAddCommGroup E] : UnitBall E := ⟨0, by simp⟩

/-- Subdivide the segment from zero to any point into uniformly short steps. -/
lemma ball_bounded {f : UnitBall E → Y} (hf : UniformContinuous f) :
    ∃ M, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.mp hf 1 one_pos
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt hδ
  let n := a+1
  have hn : (0 : ℝ) < n := by unfold n; positivity
  have hs : 1 / (n : ℝ) < δ := by simpa [n] using ha
  refine ⟨‖f (center E)‖ + n, fun x => ?_⟩
  let g (j : ℕ) (hj : j ≤ n) : UnitBall E :=
    ⟨((j : ℝ) / n) • x.val, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one hn).2 (by exact_mod_cast hj))).trans x.property⟩
  have hu (j : ℕ) (hj : j ≤ n) : ‖f (g j hj)‖ ≤ ‖f (center E)‖ + j := by
    induction j with
    | zero =>
      have hz : g 0 hj = center E := Subtype.ext (by simp [g, center])
      rw [hz, Nat.cast_zero, add_zero]
    | succ j ih =>
      have hj' : j ≤ n := by omega
      have hd : dist (g (j+1) hj) (g j hj') < δ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        change ‖(((j+1 : ℕ) : ℝ) / n) • x.val - ((j : ℝ) / n) • x.val‖ < δ
        rw [← sub_smul, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) x.property) hs
      have hw := he hd
      rw [dist_eq_norm] at hw
      rw [Nat.cast_add, Nat.cast_one]
      linarith [ih hj', norm_le_norm_sub_add (f (g (j+1) hj)) (f (g j hj'))]
  have hg : g n le_rfl = x := Subtype.ext (by simp [g, hn.ne'])
  exact hg ▸ hu n le_rfl

end Coarse
