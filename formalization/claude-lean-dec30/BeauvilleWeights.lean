import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# BeauvilleWeights

This file formalizes the weight monotonicity step from "Survival at all weights".
For a selection with nonzero term the weight is `w(J) = -1 + Σ (p - 1)`, with one
summand per internal link. Each edge weight `p - 1` is a natural number at most `1`.

* A path is a nonempty list `old : List ℕ` of edge weights, each `≤ 1`.
* A refinement replaces every old edge by a nonempty block of new edges.
  A block of length one keeps the old weight. A block of length `≥ 2` contains no
  two adjacent zeros.
* Arbitrary lists `pre` and `suf` of extra edges are attached at the two ends.

We prove `-1 + Σ old ≤ -1 + Σ (pre ++ flatten blocks ++ suf)`.

We also prove the consequence for downward closures in a poset of selections. Suppose
the weight is monotone on nonzero terms. Then every nonzero element of the downward
closure of `{empty} ∪ {nonzero terms of weight ≤ q}` has weight `≤ q`.

The geometric facts used in the manuscript are taken as hypotheses here. These are the
degree bound `p ≤ 2` (edge weight `≤ 1`) and the absence of consecutive degree-one links.
-/

namespace BeauvilleWeights

/-- No two adjacent entries of the list are both zero. -/
def NoTwoZeros : List ℕ → Prop
  | a :: b :: t => (a ≠ 0 ∨ b ≠ 0) ∧ NoTwoZeros (b :: t)
  | _ => True

/-- An admissible block replacing an old edge of weight `x`. -/
def BlockOK (x : ℕ) (b : List ℕ) : Prop :=
  b ≠ [] ∧ (b.length = 1 → b = [x]) ∧ (2 ≤ b.length → NoTwoZeros b)

lemma block_sum (b : List ℕ) (h2 : 2 ≤ b.length) (hc : NoTwoZeros b) : 1 ≤ b.sum := by
  cases b with
  | nil => simp at h2
  | cons x t =>
    cases t with
    | nil => simp at h2
    | cons y s =>
      simp only [NoTwoZeros] at hc
      obtain ⟨h, -⟩ := hc
      rw [List.sum_cons, List.sum_cons]
      omega

lemma block_ge (x : ℕ) (hx : x ≤ 1) (b : List ℕ) (h : BlockOK x b) : x ≤ b.sum := by
  obtain ⟨hne, h1, h2⟩ := h
  cases b with
  | nil => exact absurd rfl hne
  | cons y t =>
    cases t with
    | nil =>
      have hb := h1 rfl
      rw [hb]
      simp
    | cons z s =>
      have := block_sum (y :: z :: s) (by simp only [List.length_cons]; omega)
        (h2 (by simp only [List.length_cons]; omega))
      omega

lemma sum_le (old : List ℕ) (blocks : List (List ℕ))
    (hF : List.Forall₂ BlockOK old blocks) (hb : ∀ x ∈ old, x ≤ 1) :
    old.sum ≤ (blocks.map List.sum).sum := by
  induction hF with
  | nil => simp
  | @cons a b l₁ l₂ hab _ ih =>
    simp only [List.sum_cons, List.map_cons]
    have h1 := block_ge a (hb a (by simp)) b hab
    have h2 := ih (fun x hx => hb x (by simp [hx]))
    omega

lemma flatten_sum (blocks : List (List ℕ)) :
    (blocks.flatten).sum = (blocks.map List.sum).sum := by
  induction blocks with
  | nil => simp
  | cons b bs ih => simp [List.sum_append, ih]

/-- Scope: weight monotonicity under refinement. The old edge weights are at most `1`.
Each old edge is replaced by an admissible block of new edges, and arbitrary extra edges
are attached at both ends. Then the weight `-1 + Σ` does not decrease. -/
theorem weight_mono (old pre suf : List ℕ) (blocks : List (List ℕ))
    (_hold : old ≠ []) (hb : ∀ x ∈ old, x ≤ 1)
    (hF : List.Forall₂ BlockOK old blocks) :
    (-1 : ℤ) + (old.sum : ℤ) ≤ -1 + ((pre ++ blocks.flatten ++ suf).sum : ℤ) := by
  have h1 := sum_le old blocks hF hb
  have h2 := flatten_sum blocks
  have h3 : old.sum ≤ (pre ++ blocks.flatten ++ suf).sum := by
    rw [List.sum_append, List.sum_append]
    omega
  have h4 := (Nat.cast_le (α := ℤ)).mpr h3
  linarith

/-- Scope: downward closure consequence. Let the weight be monotone on nonzero terms,
and let `e` be the least (empty) selection. Then every nonzero element of the downward
closure of `{e} ∪ {nonzero terms of weight ≤ q}` has weight `≤ q`. In other words, no
nonzero higher weights enter `H_q`. -/
theorem downward_closure_weight {α : Type*} [PartialOrder α] (nz : α → Prop) (w : α → ℤ)
    (e : α) (q : ℤ) (he : ∀ J, e ≤ J) (he' : nz e → w e ≤ q)
    (mono : ∀ J J', J ≤ J' → nz J → nz J' → w J ≤ w J')
    (J : α) (hJ : ∃ K, J ≤ K ∧ (K = e ∨ (nz K ∧ w K ≤ q))) (hnz : nz J) :
    w J ≤ q := by
  obtain ⟨K, hJK, hK | ⟨hK, hwK⟩⟩ := hJ
  · rw [hK] at hJK
    have hJe : J = e := le_antisymm hJK (he J)
    rw [hJe] at hnz ⊢
    exact he' hnz
  · exact le_trans (mono J K hJK hnz hK) hwK

end BeauvilleWeights

#print axioms BeauvilleWeights.weight_mono
#print axioms BeauvilleWeights.downward_closure_weight
