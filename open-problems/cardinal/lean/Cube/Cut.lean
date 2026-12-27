import Cube.Plan

/-! Charges above a cut and positive charges on the cut. -/

namespace Cube.Flux

open Finset Chord

variable {M : Type*} [Fintype M] {s g : Finset M} {h u : M → ℝ} {p : M → M → ℝ}

def Upper (h : M → ℝ) (s : Finset M) : Prop :=
  ∀ x ∈ s, ∀ y, h x ≤ h y → y ∈ s

def First (h : M → ℝ) (s g : Finset M) : Prop :=
  g ⊆ s ∧ ∀ x ∈ g, ∀ y ∈ s, h x ≤ h y

def Ascends (h u : M → ℝ) : Prop :=
  ∃ p, Plan u p ∧ ∀ x y, 0 < p x y → h x < h y

lemma closed_sum [DecidableEq M] (hp : Plan u p)
    (hs : ∀ x ∈ s, ∀ y, 0 < p x y → y ∈ s) :
    ∑ y ∈ s, u y = ∑ x ∈ sᶜ, ∑ y ∈ s, p x y := by
  calc
    _ = ∑ y ∈ s, ((∑ x, p x y) - ∑ x, p y x) :=
      sum_congr rfl fun y _ => (hp.net y).symm
    _ = (∑ x, ∑ y ∈ s, p x y) - ∑ x ∈ s, ∑ y ∈ s, p x y := by
      rw [sum_sub_distrib, sum_comm (f := fun y x => p x y)]
      congr 1
      apply sum_congr rfl
      intro x hx
      symm
      refine sum_subset (subset_univ _) ?_
      intro y _ hy
      exact le_antisymm (not_lt.mp fun hl => hy (hs x hx y hl)) (hp.nonneg _ _)
    _ = _ := by
      rw [← sum_compl_add_sum s (fun x => ∑ y ∈ s, p x y), add_sub_cancel_right]

lemma stationary (hp : Plan u p) (hs : Upper h s)
    (he : ∀ x y, 0 < p x y → h x = h y) : ∑ y ∈ s, u y = 0 := by
  classical
  rw [closed_sum hp (fun x hx y hl => hs x hx y (he x y hl).le)]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  exact le_antisymm (not_lt.mp fun hl => (mem_compl.mp hx) (hs y hy x (he x y hl).ge))
    (hp.nonneg x y)

lemma Ascends.nonneg (ha : Ascends h u) (hs : Upper h s) : 0 ≤ ∑ y ∈ s, u y := by
  classical
  obtain ⟨p, hp, he⟩ := ha
  rw [closed_sum hp (fun x hx y hl => hs x hx y (he x y hl).le)]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => hp.nonneg x y

lemma Ascends.on_first (ha : Ascends h u) (hs : Upper h s) (hg : First h s g) :
    ∑ y ∈ g, max (u y) 0 ≤ ∑ y ∈ s, u y := by
  classical
  obtain ⟨p, hp, he⟩ := ha
  rw [closed_sum hp (fun x hx y hl => hs x hx y (he x y hl).le), sum_comm]
  calc
    _ = ∑ y ∈ g, ∑ x ∈ sᶜ, p x y := by
      refine sum_congr rfl fun y hy => ?_
      rw [← hp.recv]
      symm
      refine sum_subset (subset_univ _) ?_
      intro x _ hx
      have hh := hg.2 y hy x (not_not.mp (mt mem_compl.mpr hx))
      exact le_antisymm (not_lt.mp fun hl => not_lt_of_ge hh (he x y hl)) (hp.nonneg x y)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hg.1 fun y _ _ =>
      sum_nonneg fun x _ => hp.nonneg x y

lemma Ascends.nonconstant (ha : Ascends h u) (hn : ∃ x, u x ≠ 0) :
    ∃ x y, h x < h y := by
  obtain ⟨p, hp, he⟩ := ha
  obtain ⟨x, hx⟩ := hn
  by_contra hno
  have hz : ∀ x y, p x y = 0 := fun x y =>
    le_antisymm (not_lt.mp fun hl => hno ⟨x, y, he x y hl⟩) (hp.nonneg x y)
  apply hx
  rw [← hp.net x]
  simp [hz]

end Cube.Flux
