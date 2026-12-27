import Skew.Moments

/-!
Symmetries of a finite state sum force the constant entries and two-orbit
Gram matrices used in the layer calculation. This step works equally well
when the two coordinate systems describe distinct blocks.
-/

namespace Canopy
noncomputable section

variable {α I J : Type} [Fintype α] [Fintype I] [Fintype J]

def Same (f h f' h' : α → ℝ) : Prop :=
  ∃ e : Equiv.Perm α, (∀ t, f' (e t) = f t) ∧ (∀ t, h' (e t) = h t)

theorem Same.dot_eq {f h f' h' : α → ℝ} (p : Same f h f' h') :
    dot f h = dot f' h' := by
  obtain ⟨e,he,h'e⟩ := p
  exact Fintype.sum_equiv e _ _ fun t => by simp only [he,h'e]

def TwoOrbits (X Y : I → α → ℝ) : Prop :=
  ∀ i j k l : I, (i = j ↔ k = l) → Same (X i) (Y j) (X k) (Y l)

omit [Fintype I] in
lemma two_entries [DecidableEq I] (X Y : I → α → ℝ) (i j : I)
    (hij : i ≠ j) (h : TwoOrbits X Y) (k l : I) :
    dot (X k) (Y l) = dot (X i) (Y j) +
      if k = l then dot (X i) (Y i) - dot (X i) (Y j) else 0 := by
  by_cases hk : k = l
  · rw [if_pos hk, (h k l i i (by simp [hk])).dot_eq]
    ring
  · rw [if_neg hk, add_zero]
    exact (h k l i j (by simp [hk,hij])).dot_eq

theorem two_orbit_orthogonal [DecidableEq I]
    (a b : I → ℝ) (X Y : I → α → ℝ)
    (i j : I) (hij : i ≠ j) (h : TwoOrbits X Y)
    (ha : ∑ k, a k = 0) (hab : dot a b = 0) :
    dot (lin a X) (lin b Y) = 0 := by
  rw [gram _ _ _ _ _ _ ha (two_entries _ _ i j hij h), hab, mul_zero]

theorem independent_orbits (a : I → ℝ) (X : I → α → ℝ) (b : J → ℝ)
    (Y : J → α → ℝ) (i : I) (ha : ∑ k, a k = 0)
    (h : ∀ k j, Same (X k) (Y j) (X i) (Y j)) :
    dot (lin a X) (lin b Y) = 0 := by
  exact independent _ _ _ _ (fun j => dot (X i) (Y j)) ha
    (fun k j => (h k j).dot_eq)

omit [Fintype I] in
lemma occupancy_covariance (X : I → α → ℝ) (g : α → ℝ)
    (hg : sq g ≤ 1) (hx : ∀ i t, X i t = 0 ∨ X i t = g t) (i j : I) :
    dot (X i) (X i) - dot (X i) (X j) ≤ 1 := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  apply le_trans _ hg
  apply Finset.sum_le_sum
  intro t _
  rcases hx i t with hi|hi <;> rcases hx j t with hj|hj <;>
    rw [hi,hj] <;> nlinarith [sq_nonneg (g t)]

end
end Canopy
