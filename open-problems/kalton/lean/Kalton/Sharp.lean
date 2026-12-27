import Kalton.OrderBound
import Kalton.OrderExample

/-!
# Sharpness at every scale

The same fixed separable reflexive space is an obstruction for all
control functions and all stable targets.
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace

namespace Kalton.Sharp

theorem scaled {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℝ} (hr : 0 ≤ r)
    (x y : G) : ‖r • x - r • y‖ = r * ‖x - y‖ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

/-- On the example every pair of lower and upper controls obeys
`lo (3*r) ≤ hi r`, without any continuity or monotonicity assumption. -/
theorem controls {A : Type*} {d : A → A → ℝ} (hd : Stable d) (F : Space → A)
    (lo hi : ℝ → ℝ)
    (h : ∀ x y, lo ‖x - y‖ ≤ d (F x) (F y) ∧ d (F x) (F y) ≤ hi ‖x - y‖)
    {r : ℝ} (hr : 0 ≤ r) : lo (3 * r) ≤ hi r := by
  let X (i : ℕ) := r • embed (a i)
  let Y (j : ℕ) := r • embed (b j)
  have he (i j) : ‖X i - Y j‖ = if i < j then 3 * r else r := by
    unfold X Y
    refine (scaled hr (embed (a i)) (embed (b j))).trans ?_
    rw [cross]
    split <;> ring
  have hh (i j) := h (X i) (Y j)
  apply hd.order_bound (fun i ↦ F (X i)) (fun j ↦ F (Y j))
    (L := min (lo r) (lo (3*r))) (H := max (hi r) (hi (3*r)))
  · intro i j
    have hij := hh i j
    rw [he] at hij
    split at hij
    · exact ⟨(min_le_right _ _).trans hij.1, hij.2.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_left _ _).trans hij.1, hij.2.trans (le_max_left _ _)⟩
  · intro i j hji
    have hij := (hh i j).2
    rw [he, if_neg (not_lt.mpr hji)] at hij
    exact hij
  · intro i j hij
    have he' := (hh i j).1
    rw [he, if_pos hij] at he'
    exact he'

theorem lower_bound {A : Type*} {d : A → A → ℝ} (hd : Stable d) (F : Space → A)
    (c C : ℝ) (h : ∀ x y, c * ‖x - y‖ ≤ d (F x) (F y) ∧ d (F x) (F y) ≤ C * ‖x - y‖) :
    3 * c ≤ C := by
  have ht := controls hd F (fun t ↦ c * t) (fun t ↦ C * t) h (r := 1) zero_le_one
  linarith

end Kalton.Sharp

namespace Kalton

/-- A single separable reflexive Banach space has stable distortion exactly three. -/
theorem sharp_distortion :
    CompleteSpace Sharp.Space ∧ SeparableSpace Sharp.Space ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Sharp.Space) ∧
    (∃ m : MetricSpace Sharp.Space, Stable (distance m) ∧
      ∀ x y, ‖x - y‖ / 3 ≤ distance m x y ∧ distance m x y ≤ ‖x - y‖) ∧
    ∀ (A : Type*) (d : A → A → ℝ), Stable d → ∀ (F : Sharp.Space → A) (c C : ℝ),
      (∀ x y, c * ‖x - y‖ ≤ d (F x) (F y) ∧ d (F x) (F y) ≤ C * ‖x - y‖) → 3 * c ≤ C := by
  haveI := Sharp.sep
  obtain ⟨m, hm, _, hc⟩ := stable_metrization Sharp.Space Sharp.refl
  exact ⟨Sharp.complete, Sharp.sep, Sharp.refl, ⟨m, hm, hc⟩, fun _ _ hd ↦ Sharp.lower_bound hd⟩

end Kalton
