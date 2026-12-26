import Borel.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Placing finitely many copies inside a target with interior

The construction uses centres on a line and works in every nonzero real
normed space. A ball of radius R suffices for D disjoint balls of radius
R / (2D + 1). The bound is chosen for convenience.
-/

open Set Metric

namespace BorelRepair

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- An explicit finite packing on a line. -/
theorem pack_line (p : X) {R : ℝ} (hR : 0 < R) (D : ℕ) :
    let ε := R / (2 * (D : ℝ) + 1)
    ∃ x : Fin D → X, (∀ i, ball (x i) ε ⊆ ball p R) ∧
      Pairwise (fun i j => Disjoint (ball (x i) ε) (ball (x j) ε)) := by
  let ε := R / (2 * (D : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  have hR' : ε * (2 * (D : ℝ) + 1) = R := div_mul_cancel₀ _ (by positivity)
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv'.ne']
  let x := fun i : Fin D => p + ((i.val : ℝ) * (2 * ε)) • u
  have sep {i j : Fin D} (hij : i < j) : ε + ε ≤ dist (x j) (x i) := by
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by
      simpa only [Nat.cast_succ] using
        (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt (show i.val < j.val from hij))
    unfold x
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right hij' he.le]
  refine ⟨x, ?_, ?_⟩
  · intro i
    apply ball_subset_ball'
    change ε + dist (p + ((i.val : ℝ) * (2 * ε)) • u) p ≤ R
    rw [dist_self_add_left, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    have hi : (i.val : ℝ) ≤ D := Nat.cast_le.mpr i.isLt.le
    linarith [mul_le_mul_of_nonneg_right hi he.le]
  · intro i j hij
    apply ball_disjoint_ball
    rcases lt_or_gt_of_ne hij with h | h
    · rw [dist_comm]; exact sep h
    · exact sep h

theorem pack_balls {A : Set X} (hA : (interior A).Nonempty) (D : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ x : Fin D → X, (∀ i, ball (x i) ε ⊆ A) ∧
      Pairwise (fun i j => Disjoint (ball (x i) ε) (ball (x j) ε)) := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  obtain ⟨x, hx, hd⟩ := pack_line p hR D
  exact ⟨R / (2 * (D : ℝ) + 1), by positivity, x,
    fun i => (hx i).trans (hsub.trans interior_subset), hd⟩

end BorelRepair
