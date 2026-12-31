import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MumfordWeightBox

The combinatorial core of Section 11 (CM case) of the manuscript. A vector
`b : J → ℤ` is a sum of exactly `d` sign words (each entry `±1`, chosen
independently) iff `|b j| ≤ d` and `b j ≡ d (mod 2)` for every `j`.
This includes `d = 0`, where only the zero vector occurs.

We then derive the coniveau shortening criterion. Suppose a family `S` of
characters is stable under a transitive set `T` of coordinate permutations
(the conjugation action) and has parity `n = d + 2c`. A bound `≤ d` at a
single slot `j0` for every member of `S` then makes every member realizable
by `d` sign words.

The Hodge-theoretic and representation-theoretic input is kept outside. This
includes rationality giving stability under conjugation, transitivity on the
places, and the coniveau bound at the split place. Here all of it enters only
through the explicit hypotheses `htrans`, `hS`, `hpar` and `hslot`.
-/

namespace MumfordWeightBox

/-- Single coordinate: an integer is a sum of `d` signs iff `|b| ≤ d` and
`b ≡ d (mod 2)`. -/
theorem sign_sum_single (d : ℕ) (b : ℤ) :
    (∃ s : Fin d → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧ ∑ i, s i = b) ↔
      (|b| ≤ d ∧ Even (b - d)) := by
  induction d generalizing b with
  | zero =>
    constructor
    · rintro ⟨s, -, hs⟩
      rw [Fin.sum_univ_zero] at hs
      subst hs
      simp
    · rintro ⟨h1, -⟩
      rw [abs_le] at h1
      push_cast at h1
      refine ⟨fun _ => 1, fun i => i.elim0, ?_⟩
      rw [Fin.sum_univ_zero]
      omega
  | succ d ih =>
    constructor
    · rintro ⟨s, hs1, hs⟩
      obtain ⟨h1, k, hk⟩ :=
        (ih (∑ i : Fin d, s i.succ)).1 ⟨fun i => s i.succ, fun i => hs1 _, rfl⟩
      rw [Fin.sum_univ_succ] at hs
      generalize (∑ i : Fin d, s i.succ) = B at hs hk h1
      rw [abs_le] at h1 ⊢
      push_cast at h1 hk ⊢
      rcases hs1 0 with h0 | h0
      · exact ⟨⟨by omega, by omega⟩, k, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, k - 1, by omega⟩
    · rintro ⟨h1, k, hk⟩
      rw [abs_le] at h1
      push_cast at h1 hk
      by_cases hb : b < 0
      · obtain ⟨s, hs1, hs⟩ :=
          (ih (b + 1)).2 ⟨by rw [abs_le]; omega, k + 1, by omega⟩
        refine ⟨(Fin.cons (-1 : ℤ) s : Fin (d + 1) → ℤ), ?_, ?_⟩
        · intro i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · right; simp
          · simpa using hs1 j
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
      · obtain ⟨s, hs1, hs⟩ :=
          (ih (b - 1)).2 ⟨by rw [abs_le]; omega, k, by omega⟩
        refine ⟨(Fin.cons (1 : ℤ) s : Fin (d + 1) → ℤ), ?_, ?_⟩
        · intro i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · left; simp
          · simpa using hs1 j
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega

/-- Scope: classification of vectors `b : J → ℤ` that are sums of exactly `d`
sign words `w i : J → ℤ` with entries `±1`. The condition is `|b j| ≤ d` and
`b j ≡ d (mod 2)` for all `j`, including `d = 0`. It holds for any index type
`J`, in particular any finite one. -/
theorem sign_sum_iff {J : Type*} (d : ℕ) (b : J → ℤ) :
    (∃ w : Fin d → J → ℤ, (∀ i j, w i j = 1 ∨ w i j = -1) ∧ ∀ j, ∑ i, w i j = b j) ↔
      ∀ j, |b j| ≤ d ∧ Even (b j - d) := by
  constructor
  · rintro ⟨w, h1, h2⟩ j
    exact (sign_sum_single d (b j)).1 ⟨fun i => w i j, fun i => h1 i j, h2 j⟩
  · intro h
    choose s hs1 hs2 using fun j => (sign_sum_single d (b j)).2 (h j)
    exact ⟨fun i j => s j i, fun i j => hs1 j i, hs2⟩

/-- Scope: coniveau shortening criterion. The data are `n = d + 2c`, a set `T`
of coordinate permutations acting transitively, and a `T`-stable family `S` of
characters with entries of parity `n`. A bound `|b j0| ≤ d` at the single slot
`j0` for every `b ∈ S` then makes every `b ∈ S` a sum of exactly `d` sign
words. The Hodge-theoretic origin of these hypotheses is not formalized. -/
theorem coniveau_shortening {J : Type*} (n c d : ℕ) (hnd : n = d + 2 * c)
    (T : Set (Equiv.Perm J)) (htrans : ∀ j k : J, ∃ σ ∈ T, σ j = k)
    (S : Set (J → ℤ)) (hS : ∀ b ∈ S, ∀ σ ∈ T, (fun j => b (σ j)) ∈ S)
    (hpar : ∀ b ∈ S, ∀ j, Even (b j - n))
    (j0 : J) (hslot : ∀ b ∈ S, |b j0| ≤ d) :
    ∀ b ∈ S, ∃ w : Fin d → J → ℤ,
      (∀ i j, w i j = 1 ∨ w i j = -1) ∧ ∀ j, ∑ i, w i j = b j := by
  intro b hb
  apply (sign_sum_iff d b).2
  intro j
  obtain ⟨σ, hσ, hσj⟩ := htrans j0 j
  have hbd : |b (σ j0)| ≤ d := hslot _ (hS b hb σ hσ)
  rw [hσj] at hbd
  refine ⟨hbd, ?_⟩
  obtain ⟨k, hk⟩ := hpar b hb j
  subst hnd
  push_cast at hk
  exact ⟨k + c, by omega⟩

end MumfordWeightBox

#print axioms MumfordWeightBox.sign_sum_iff
#print axioms MumfordWeightBox.coniveau_shortening
