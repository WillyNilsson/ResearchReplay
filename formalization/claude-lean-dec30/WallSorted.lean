import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# WallSorted

Counting statements for two sorted (nondecreasing) finite rational arrays `L U : Fin n → ℚ`,
following Section 3, identity (3), and Section 5 of the manuscript.

* `D q = #{k : L k < q} - #{k : U k ≤ q}` (as an integer; the shift `d_i` of the paper is
  dropped, it only translates `D`).
* `strictCount q = #{k : L k < q < U k}`, `revCount q = #{k : U k ≤ q ≤ L k}`,
  `collapsed q = #{k : L k = q = U k}`.
-/

namespace WallSorted

open Finset

/-- `D(q) = #{L k < q} - #{U k ≤ q}` as an integer. -/
def D {n : ℕ} (L U : Fin n → ℚ) (q : ℚ) : ℤ :=
  ((univ.filter fun k => L k < q).card : ℤ) - ((univ.filter fun k => U k ≤ q).card : ℤ)

/-- Positions strictly straddling `q`. -/
def strictCount {n : ℕ} (L U : Fin n → ℚ) (q : ℚ) : ℕ :=
  (univ.filter fun k => L k < q ∧ q < U k).card

/-- Positions with reversed bounds around `q`. -/
def revCount {n : ℕ} (L U : Fin n → ℚ) (q : ℚ) : ℕ :=
  (univ.filter fun k => U k ≤ q ∧ q ≤ L k).card

/-- Positions collapsed at `q`. -/
def collapsed {n : ℕ} (L U : Fin n → ℚ) (q : ℚ) : ℕ :=
  (univ.filter fun k => L k = q ∧ U k = q).card

lemma term (a b q : ℚ) :
    ((if a < q then 1 else 0 : ℤ) - (if b ≤ q then 1 else 0 : ℤ)) =
      (if a < q ∧ q < b then 1 else 0 : ℤ) - (if b ≤ q ∧ q ≤ a then 1 else 0 : ℤ) := by
  by_cases h1 : a < q <;> by_cases h2 : b ≤ q
  · rw [if_pos h1, if_pos h2, if_neg (fun h => absurd h.2 (not_lt.mpr h2)),
      if_neg (fun h => absurd h.2 (not_le.mpr h1))] <;> norm_num
  · rw [if_pos h1, if_neg h2, if_pos ⟨h1, not_le.mp h2⟩, if_neg (fun h => h2 h.1)] <;> norm_num
  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1), if_pos ⟨h2, not_lt.mp h1⟩] <;> norm_num
  · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1)] <;> norm_num

/-- Identity: `D(q) = #{L<q<U} - #{U ≤ q ≤ L}` (no monotonicity needed). -/
theorem D_eq {n : ℕ} (L U : Fin n → ℚ) (q : ℚ) :
    D L U q = (strictCount L U q : ℤ) - (revCount L U q : ℤ) := by
  unfold D strictCount revCount
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => term (L k) (U k) q)

/-- For sorted arrays the two counts cannot both be positive. -/
theorem not_both_pos {n : ℕ} {L U : Fin n → ℚ} (hL : Monotone L) (hU : Monotone U) (q : ℚ) :
    ¬ (0 < strictCount L U q ∧ 0 < revCount L U q) := by
  rintro ⟨h1, h2⟩
  unfold strictCount at h1
  unfold revCount at h2
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h2
  rw [Finset.mem_filter] at hi hj
  rcases le_total i j with hij | hij
  · have := hU hij
    linarith [hi.2.2, hj.2.1]
  · have := hL hij
    linarith [hi.2.1, hj.2.2]

lemma dichotomy {n : ℕ} {L U : Fin n → ℚ} (hL : Monotone L) (hU : Monotone U) (q : ℚ) :
    strictCount L U q = 0 ∨ revCount L U q = 0 := by
  by_contra h
  push_neg at h
  exact not_both_pos hL hU q ⟨Nat.pos_of_ne_zero h.1, Nat.pos_of_ne_zero h.2⟩

/-- The strict count is exactly `max(0, D)`. -/
theorem strictCount_eq_max {n : ℕ} {L U : Fin n → ℚ} (hL : Monotone L) (hU : Monotone U)
    (q : ℚ) : (strictCount L U q : ℤ) = max 0 (D L U q) := by
  rw [D_eq]
  rcases dichotomy hL hU q with h | h
  · have hr : (strictCount L U q : ℤ) - (revCount L U q : ℤ) ≤ 0 := by omega
    rw [max_eq_left hr]
    omega
  · have hr : (0:ℤ) ≤ (strictCount L U q : ℤ) - (revCount L U q : ℤ) := by omega
    rw [max_eq_right hr]
    omega

/-- Interlacing: if `D ≥ -1` everywhere and `D ≥ 0` off a finite set `S`, then `L k ≤ U k`.
(The hypothesis `D ≥ -1` is part of the manuscript's setting; it is not needed here.) -/
theorem interlace {n : ℕ} {L U : Fin n → ℚ} (hL : Monotone L) (hU : Monotone U)
    (S : Finset ℚ) (_hge : ∀ q, -1 ≤ D L U q) (hS : ∀ q, q ∉ S → 0 ≤ D L U q)
    (k : Fin n) : L k ≤ U k := by
  by_contra hk
  push_neg at hk
  have key : ∀ q, U k < q → q < L k → D L U q < 0 := by
    intro q h1 h2
    unfold D
    have hAB : (univ.filter fun j => L j < q) ⊆ (univ.filter fun j => U j ≤ q) := by
      intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, ?_⟩
      rcases le_total j k with h | h
      · linarith [hU h]
      · have := hL h
        linarith [hj.2]
    have hne : (univ.filter fun j => L j < q).card ≠ (univ.filter fun j => U j ≤ q).card := by
      intro heq
      have hset := Finset.eq_of_subset_of_card_le hAB heq.ge
      have hkB : k ∈ (univ.filter fun j => U j ≤ q) := by
        rw [mem_filter]
        exact ⟨mem_univ _, h1.le⟩
      rw [← hset, mem_filter] at hkB
      linarith [hkB.2]
    have := card_le_card hAB
    omega
  obtain ⟨q, hq1, hq2, hqS⟩ : ∃ q, U k < q ∧ q < L k ∧ q ∉ S := by
    by_cases hT : (S.filter fun s => U k < s).Nonempty
    · obtain ⟨m, hmT, hmle⟩ : ∃ m ∈ S.filter (fun s => U k < s),
          ∀ s ∈ S.filter (fun s => U k < s), m ≤ s :=
        ⟨_, Finset.min'_mem _ hT, fun s hs => Finset.min'_le _ s hs⟩
      have hmgt : U k < m := (mem_filter.mp hmT).2
      have hmin := lt_min hk hmgt
      have hml := min_le_left (L k) m
      have hmr := min_le_right (L k) m
      refine ⟨(U k + min (L k) m) / 2, by linarith, by linarith, ?_⟩
      intro hmem
      have hlt : U k < (U k + min (L k) m) / 2 := by linarith
      have hle := hmle _ (mem_filter.mpr ⟨hmem, hlt⟩)
      linarith
    · refine ⟨(U k + L k) / 2, by linarith, by linarith, ?_⟩
      intro hmem
      apply hT
      exact ⟨_, mem_filter.mpr ⟨hmem, by linarith⟩⟩
  have h1 := key q hq1 hq2
  have h2 := hS q hqS
  omega

/-- Under interlacing, reversed positions are exactly collapsed positions. -/
lemma revCount_eq_collapsed {n : ℕ} {L U : Fin n → ℚ} (hI : ∀ k, L k ≤ U k) (q : ℚ) :
    revCount L U q = collapsed L U q := by
  unfold revCount collapsed
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have := hI k
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2.le, h1.ge⟩

/-- `D(q) = -1` iff exactly one position is collapsed at `q` (sorted, interlaced arrays). -/
theorem D_eq_neg_one_iff {n : ℕ} {L U : Fin n → ℚ} (hL : Monotone L) (hU : Monotone U)
    (hI : ∀ k, L k ≤ U k) (q : ℚ) : D L U q = -1 ↔ collapsed L U q = 1 := by
  rw [D_eq, ← revCount_eq_collapsed hI]
  rcases dichotomy hL hU q with h | h <;> constructor <;> intro h' <;> omega

/-- If moreover `D(q) ≥ -1`, at most one position is collapsed at `q`. -/
theorem collapsed_le_one {n : ℕ} {L U : Fin n → ℚ} (hL : Monotone L) (hU : Monotone U)
    (hI : ∀ k, L k ≤ U k) (q : ℚ) (hge : -1 ≤ D L U q) : collapsed L U q ≤ 1 := by
  rw [D_eq] at hge
  rw [← revCount_eq_collapsed hI q]
  rcases dichotomy hL hU q with h | h <;> omega

end WallSorted

-- Scope: identity (3) in count form, valid for any finite rational arrays.
#print axioms WallSorted.D_eq
-- Scope: for sorted arrays the strict and reversed counts are never both positive.
#print axioms WallSorted.not_both_pos
-- Scope: strict count equals max(0, D) for sorted arrays.
#print axioms WallSorted.strictCount_eq_max
-- Scope: interlacing L k ≤ U k from D ≥ -1 everywhere and D ≥ 0 off a finite set.
#print axioms WallSorted.interlace
-- Scope: D = -1 iff exactly one collapsed position (sorted, interlaced arrays).
#print axioms WallSorted.D_eq_neg_one_iff
-- Scope: at most one collapsed position when D ≥ -1.
#print axioms WallSorted.collapsed_le_one
