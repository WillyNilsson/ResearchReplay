import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# WallSweep

A purely combinatorial version of the sweep in Section 5 ("Sweeping the walls").

* `sweep_card` : if the membership of every element in the consecutive cells
  `C 0, C 1, …` is contiguous, then the union over cells `0..N` has cardinality
  `card (C 0) + ∑_{i<N} (card (C (i+1)) - card (C i ∩ C (i+1)))`.
* `interval_contiguous` : simultaneous strict membership of a weakly increasing
  sequence of sample points in a tuple of open intervals is contiguous.
* `card_union_isolated` : disjoint isolated-wall correction.
-/

namespace WallSweep

open Finset

variable {α : Type*} [DecidableEq α]

/-- `range (k+1) = insert k (range k)`, proved directly. -/
lemma range_add_one_eq (k : ℕ) : Finset.range (k + 1) = insert k (Finset.range k) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_range]
  omega

/-- Cardinality of a disjoint union. -/
lemma card_union_disj {s t : Finset α} (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card := by
  have := Finset.card_union_add_card_inter s t
  rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty] at this
  omega

/-- Scope: the finite sweep identity for contiguous memberships, no geometry. -/
theorem sweep_card (C : ℕ → Finset α)
    (hcont : ∀ x a b c, a ≤ b → b ≤ c → x ∈ C a → x ∈ C c → x ∈ C b) (N : ℕ) :
    ((Finset.range (N + 1)).biUnion C).card
      = (C 0).card + ∑ i ∈ Finset.range N, ((C (i + 1)).card - (C i ∩ C (i + 1)).card) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hU : (Finset.range (n + 1 + 1)).biUnion C
        = (Finset.range (n + 1)).biUnion C ∪ C (n + 1) := by
      rw [range_add_one_eq (n + 1), Finset.biUnion_insert, Finset.union_comm]
    have hI : (Finset.range (n + 1)).biUnion C ∩ C (n + 1) = C n ∩ C (n + 1) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨i, hi, hx⟩, hx'⟩
        exact ⟨hcont x i n (n + 1) (by omega) (by omega) hx hx', hx'⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨⟨n, by omega, hx⟩, hx'⟩
    have h1 := Finset.card_union_add_card_inter ((Finset.range (n + 1)).biUnion C) (C (n + 1))
    rw [hI] at h1
    have h2 : (C n ∩ C (n + 1)).card ≤ (C (n + 1)).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [hU, Finset.sum_range_succ]
    omega

omit [DecidableEq α] in
/-- Scope: contiguity of simultaneous strict membership of weakly increasing
sample points `p` in the tuple of open intervals `(lo x j, hi x j)`, `j : ι`. -/
theorem interval_contiguous {ι : Type*} (S : Finset α) (lo hi : α → ι → ℝ)
    (p : ℕ → ℝ) (hp : Monotone p) (C : ℕ → Finset α)
    (hC : ∀ b x, x ∈ C b ↔ x ∈ S ∧ ∀ j, lo x j < p b ∧ p b < hi x j) :
    ∀ x a b c, a ≤ b → b ≤ c → x ∈ C a → x ∈ C c → x ∈ C b := by
  intro x a b c hab hbc ha hc
  rw [hC] at ha hc ⊢
  exact ⟨ha.1, fun j => ⟨lt_of_lt_of_le (ha.2 j).1 (hp hab),
    lt_of_le_of_lt (hp hbc) (hc.2 j).2⟩⟩

/-- Scope: the sweep identity specialised to tuples of open intervals. -/
theorem sweep_card_intervals {ι : Type*} (S : Finset α) (lo hi : α → ι → ℝ)
    (p : ℕ → ℝ) (hp : Monotone p) (C : ℕ → Finset α)
    (hC : ∀ b x, x ∈ C b ↔ x ∈ S ∧ ∀ j, lo x j < p b ∧ p b < hi x j) (N : ℕ) :
    ((Finset.range (N + 1)).biUnion C).card
      = (C 0).card + ∑ i ∈ Finset.range N, ((C (i + 1)).card - (C i ∩ C (i + 1)).card) :=
  sweep_card C (interval_contiguous S lo hi p hp C hC) N

/-- Scope: disjoint isolated-wall correction: adding pairwise disjoint extra
finite sets, each disjoint from `U`, adds their cardinalities. -/
theorem card_union_isolated (U : Finset α) (E : ℕ → Finset α) (M : ℕ)
    (hE : ∀ c d, c < M → d < M → c ≠ d → Disjoint (E c) (E d))
    (hU : ∀ c, c < M → Disjoint U (E c)) :
    (U ∪ (Finset.range M).biUnion E).card = U.card + ∑ c ∈ Finset.range M, (E c).card := by
  induction M with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun c d hc hd hcd => hE c d (by omega) (by omega) hcd)
      (fun c hc => hU c (by omega))
    have hB : (Finset.range (m + 1)).biUnion E = E m ∪ (Finset.range m).biUnion E := by
      rw [range_add_one_eq m, Finset.biUnion_insert]
    have hdisj : Disjoint (U ∪ (Finset.range m).biUnion E) (E m) := by
      rw [Finset.disjoint_union_left]
      refine ⟨hU m (by omega), ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      rw [Finset.mem_range] at hi
      exact hE i m (by omega) (by omega) (by omega)
    have heq : U ∪ (E m ∪ (Finset.range m).biUnion E)
        = (U ∪ (Finset.range m).biUnion E) ∪ E m := by
      ext x
      simp only [Finset.mem_union]
      tauto
    rw [hB, heq, card_union_disj hdisj, ih', Finset.sum_range_succ]
    omega

/-- Scope: full wall formula: sweep over open cells plus isolated wall tuples. -/
theorem sweep_with_isolated (C : ℕ → Finset α)
    (hcont : ∀ x a b c, a ≤ b → b ≤ c → x ∈ C a → x ∈ C c → x ∈ C b) (N : ℕ)
    (E : ℕ → Finset α) (M : ℕ)
    (hE : ∀ c d, c < M → d < M → c ≠ d → Disjoint (E c) (E d))
    (hU : ∀ c, c < M → Disjoint ((Finset.range (N + 1)).biUnion C) (E c)) :
    ((Finset.range (N + 1)).biUnion C ∪ (Finset.range M).biUnion E).card
      = (C 0).card + ∑ i ∈ Finset.range N, ((C (i + 1)).card - (C i ∩ C (i + 1)).card)
        + ∑ c ∈ Finset.range M, (E c).card := by
  rw [card_union_isolated _ E M hE hU, sweep_card C hcont N]

end WallSweep

#print axioms WallSweep.sweep_card
#print axioms WallSweep.interval_contiguous
#print axioms WallSweep.sweep_card_intervals
#print axioms WallSweep.card_union_isolated
#print axioms WallSweep.sweep_with_isolated
