import Cube.Rounding
import Mathlib.Algebra.BigOperators.Field

/-! A finite invariant state space and the bounds inherited by all differences. -/

namespace Cube.Rounding

open Finset

noncomputable section

variable {ι : Type*} {D : List (Grid ι)} {M : Finset (Grid ι)}
  {a x : Grid ι} {f : Grid ι → ℝ}

/-- The chosen states contain the origin and channels and are invariant under
all dyadic roundings with the channel shifts. -/
structure Stable (M : Finset (Grid ι)) (D : List (Grid ι)) : Prop where
  origin : (0 : Grid ι) ∈ M
  channels : ∀ a ∈ D, a ∈ M
  invariant : ∀ x ∈ M, ∀ s : List (Grid ι), s.Subperm D → half (x + s.sum) ∈ M

variable [DecidableEq (Grid ι)]

theorem Stable.next_pair (hs : Stable M D) (ha : a ∈ D) (hx : x ∈ M) (hxa : x+a ∈ M)
    {s : List (Grid ι)} (ht : s.Sublist (D.erase a)) :
    half (x+s.sum) ∈ M ∧ half (x+s.sum) + a ∈ M := by
  refine ⟨hs.invariant x hx s (ht.subperm.trans (List.erase_subperm _ _)), ?_⟩
  have hp := (ht.cons₂ a).subperm.trans (List.perm_cons_erase ha).symm.subperm
  have he : x + a + (a :: s).sum = x + s.sum + a + a := by
    rw [List.sum_cons]
    ac_rfl
  simpa only [he, half_dup] using hs.invariant _ hxa _ hp

theorem Stable.bounds (hs : Stable M D) (ha : a ∈ D) {lo hi : ℝ}
    (hb : ∀ x ∈ M, x+a ∈ M → jump a f x ∈ Set.Icc lo hi)
    (m : ℕ) (hx : x ∈ M) (hxa : x+a ∈ M) :
    jump a (walk D m f) x ∈ Set.Icc lo hi := by
  induction m generalizing x with
  | zero => exact hb x hx hxa
  | succ m ih =>
    rw [jump_walk_succ ha, lower]
    refine roll_bounds fun s ht => ?_
    obtain ⟨hu, hv⟩ := hs.next_pair ha hx hxa ht
    exact ih hu hv

theorem Stable.start (hs : Stable M D) (ha : a ∈ D) {lo hi : ℝ}
    (hb : ∀ x ∈ M, x+a ∈ M → jump a f x ∈ Set.Icc lo hi) (m : ℕ) :
    jump a (walk D m f) 0 ∈ Set.Icc lo hi :=
  hs.bounds ha hb m hs.origin (by simpa using hs.channels a ha)

omit [DecidableEq (Grid ι)] in
theorem roll_combo {J : Type*} (F : J → Grid ι → ℝ) (c : J → ℝ) (A : Finset J)
    (D : List (Grid ι)) (x : Grid ι) :
    roll D (fun y => ∑ j ∈ A, F j y * c j) x = ∑ j ∈ A, roll D (F j) x * c j := by
  induction D generalizing x with
  | nil => rfl
  | cons a D ih =>
    simp only [roll_cons, avg, ih]
    rw [← sum_add_distrib, Finset.sum_div]
    exact sum_congr rfl fun j _ => by ring

omit [DecidableEq (Grid ι)] in
theorem walk_combo {J : Type*} (F : J → Grid ι → ℝ) (c : J → ℝ) (A : Finset J)
    (D : List (Grid ι)) (m : ℕ) (x : Grid ι) :
    walk D m (fun y => ∑ j ∈ A, F j y * c j) x = ∑ j ∈ A, walk D m (F j) x * c j := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [walk, lower]
    have he := roll_combo (fun j => walk D m (F j) ∘ half) c A D x
    simp only [Function.comp_def] at he
    simp only [Function.comp_def, ih, he, mul_sum, mul_assoc]

omit [DecidableEq (Grid ι)] in
theorem jump_combo {J : Type*} (F : J → Grid ι → ℝ) (c : J → ℝ) (A : Finset J)
    (D : List (Grid ι)) (m : ℕ) (x a : Grid ι) :
    jump a (walk D m (fun y => ∑ j ∈ A, F j y * c j)) x =
      ∑ j ∈ A, jump a (walk D m (F j)) x * c j := by
  simp only [jump, walk_combo, sub_mul, sum_sub_distrib]

end
end Cube.Rounding
