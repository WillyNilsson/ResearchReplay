import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MixedTracePrefix

A formalization of the combinatorial core of `D_*` in the subsection
"The best uniform exponent for a prescribed array".

Conventions:
* A nondecreasing list of length `d` is a function `S : ℕ → ℤ` with
  `S i ≤ S j` for `i ≤ j < d`.
* The prefix sum of length `k` is `∑ i ∈ range k, S i`, for `0 ≤ k ≤ d`.
  The case `k = 0` is the empty prefix.
* Rows are `L b`, for `b < B`.
* For a sorted row, `λ_r(L_b)` is the sum of its `r` smallest entries.
  This is exactly its prefix sum `∑ h ∈ range r, L b h`.

Scope: we take the option "min over all `j` has the displayed `D_*` with explicit
witnesses". Here `F_j` is the minimum over admissible lengths `a_j ≤ r ≤ b_j`,
with `a_j = j - d` (truncated) and `b_j = min j d`. The identification of `F_j`
with `λ_j` of the multiset `{S_h} ⨿ {0}^d` is not formalized, since that would
require a general sorted-selection function on multisets.
-/

namespace MixedTracePrefix

open Finset

lemma tail_nonpos (S : ℕ → ℤ) : ∀ d k, k ≤ d →
    ∑ i ∈ range d, min (S i) 0 ≤ ∑ i ∈ range k, min (S i) 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    exact le_refl _
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [sum_range_succ]
      have h1 := ih k (by omega)
      have h2 : min (S n) 0 ≤ 0 := min_le_right _ _
      linarith
    · have : k = n + 1 := by omega
      subst this
      exact le_refl _

lemma witness (S : ℕ → ℤ) : ∀ d, (∀ i j, i ≤ j → j < d → S i ≤ S j) →
    ∃ k ≤ d, ∑ i ∈ range k, S i = ∑ i ∈ range d, min (S i) 0 := by
  intro d
  induction d with
  | zero => intro _; exact ⟨0, le_refl _, by simp⟩
  | succ n ih =>
    intro hS
    by_cases hn : S n < 0
    · refine ⟨n + 1, le_refl _, ?_⟩
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have : S i ≤ S n := hS i n (by omega) (by omega)
      rw [min_eq_left (by omega)]
    · obtain ⟨k, hk, hsum⟩ := ih (fun i j hij hj => hS i j hij (by omega))
      refine ⟨k, by omega, ?_⟩
      rw [sum_range_succ, min_eq_right (by omega), add_zero]
      exact hsum

/-- The sum of `min (S i) 0` is the sum of the negative entries. -/
theorem sum_min_eq_sum_neg (S : ℕ → ℤ) (d : ℕ) :
    ∑ i ∈ range d, min (S i) 0 = ∑ i ∈ (range d).filter (fun i => S i < 0), S i := by
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs with h <;> omega

-- Scope: for a nondecreasing list of length d, the minimum of all prefix sums
-- (including the empty one) equals the sum of its negative entries `∑ min (S i) 0`.
theorem prefix_min (S : ℕ → ℤ) (d : ℕ) (hS : ∀ i j, i ≤ j → j < d → S i ≤ S j) :
    IsLeast {x | ∃ k ≤ d, x = ∑ i ∈ range k, S i} (∑ i ∈ range d, min (S i) 0) := by
  constructor
  · obtain ⟨k, hk, h⟩ := witness S d hS
    exact ⟨k, hk, h.symm⟩
  · rintro x ⟨k, hk, rfl⟩
    have h1 := tail_nonpos S d k hk
    have h2 : ∑ i ∈ range k, min (S i) 0 ≤ ∑ i ∈ range k, S i :=
      sum_le_sum (fun i _ => min_le_left _ _)
    exact le_trans h1 h2

-- Scope: columnwise sums of nondecreasing rows form a nondecreasing list.
theorem columns_monotone (B d : ℕ) (L : ℕ → ℕ → ℤ)
    (hL : ∀ b < B, ∀ i j, i ≤ j → j < d → L b i ≤ L b j) :
    ∀ i j, i ≤ j → j < d → ∑ b ∈ range B, L b i ≤ ∑ b ∈ range B, L b j := by
  intro i j hij hj
  apply sum_le_sum
  intro b hb
  exact hL b (mem_range.mp hb) i j hij hj

-- Scope: the sum over rows of the row prefix sums equals the prefix sum of the column sums.
theorem row_prefix_eq (B k : ℕ) (L : ℕ → ℕ → ℤ) :
    ∑ b ∈ range B, ∑ h ∈ range k, L b h = ∑ h ∈ range k, ∑ b ∈ range B, L b h :=
  sum_comm

-- Scope: min over j ∈ [0, 2d] of F_j equals -D_*, where
-- F_j = min over admissible r of ∑_b λ_r(L_b) and D_* = ∑_h max(0, -S_h).
-- Witnesses are explicit: j = r = (number of negative S_h).
theorem min_F_eq_neg_Dstar (B d : ℕ) (L : ℕ → ℕ → ℤ)
    (hL : ∀ b < B, ∀ i j, i ≤ j → j < d → L b i ≤ L b j) :
    IsLeast {x | ∃ j ≤ 2 * d, ∃ r, j - d ≤ r ∧ r ≤ min j d ∧
        x = ∑ b ∈ range B, ∑ h ∈ range r, L b h}
      (-(∑ h ∈ range d, max 0 (-(∑ b ∈ range B, L b h)))) := by
  have hmono := columns_monotone B d L hL
  have key := prefix_min (fun h => ∑ b ∈ range B, L b h) d hmono
  have hD : -(∑ h ∈ range d, max 0 (-(∑ b ∈ range B, L b h)))
      = ∑ h ∈ range d, min (∑ b ∈ range B, L b h) 0 := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro h _
    omega
  rw [hD]
  constructor
  · obtain ⟨k, hk, hk2⟩ := key.1
    refine ⟨k, by omega, k, by omega, by omega, ?_⟩
    rw [row_prefix_eq B k L]
    exact hk2
  · rintro x ⟨j, hj, r, hr1, hr2, rfl⟩
    rw [row_prefix_eq B r L]
    exact key.2 ⟨r, by omega, rfl⟩

end MixedTracePrefix

#print axioms MixedTracePrefix.prefix_min
#print axioms MixedTracePrefix.sum_min_eq_sum_neg
#print axioms MixedTracePrefix.columns_monotone
#print axioms MixedTracePrefix.row_prefix_eq
#print axioms MixedTracePrefix.min_F_eq_neg_Dstar
