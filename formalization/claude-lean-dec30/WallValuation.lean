import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Module WallValuation.

We have finite rows indexed by a `Fintype ι`, natural weights `r i`, integer orders
`a i` and `b i`, and a rational `0 < q < 1`. We assume `q * a i ≤ b i` for every `i`,
and that at most one row is non-strict. If `A = ∑ r i * a i = 0`, we also assume that
two distinct indices carry positive weight. The conclusion is
`min 0 A ≤ ∑ r i * b i - 1`.

The integrality step is the floor argument: an integer that is strictly larger than a
rational `x` is at least `⌊x⌋ + 1`.
-/

namespace WallValuation

open Finset

/-- Exact integer floor step: an integer strictly above a rational `x` is `≥ ⌊x⌋ + 1`. -/
theorem floor_succ_le {x : ℚ} {S : ℤ} (h : x < (S : ℚ)) : ⌊x⌋ + 1 ≤ S := by
  have := Int.floor_lt.mpr h
  omega

/-- Weighted sum inequality: `q * A ≤ ∑ r i * b i`. -/
theorem sum_le {ι : Type*} [Fintype ι] (r : ι → ℕ) (a b : ι → ℤ) (q : ℚ)
    (hb : ∀ i, q * (a i : ℚ) ≤ (b i : ℚ)) :
    q * (((∑ i, (r i : ℤ) * a i : ℤ)) : ℚ) ≤ (((∑ i, (r i : ℤ) * b i : ℤ)) : ℚ) := by
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h0 : (0 : ℚ) ≤ (r i : ℚ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left (hb i) h0
  linarith

/-- Strict version: one strict row with positive weight makes the inequality strict. -/
theorem sum_lt {ι : Type*} [Fintype ι] (r : ι → ℕ) (a b : ι → ℤ) (q : ℚ)
    (hb : ∀ i, q * (a i : ℚ) ≤ (b i : ℚ)) (k : ι) (hk : 0 < r k)
    (hks : q * (a k : ℚ) < (b k : ℚ)) :
    q * (((∑ i, (r i : ℤ) * a i : ℤ)) : ℚ) < (((∑ i, (r i : ℤ) * b i : ℤ)) : ℚ) := by
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro i _
    have h0 : (0 : ℚ) ≤ (r i : ℚ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (hb i) h0
    linarith
  · refine ⟨k, Finset.mem_univ k, ?_⟩
    have h0 : (0 : ℚ) < (r k : ℚ) := by exact_mod_cast hk
    have := mul_lt_mul_of_pos_left hks h0
    linarith

/-- If every `a i` is nonzero, some weight is positive and `A = 0`, then two distinct
indices have positive weight. -/
theorem two_pos_weights {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (a : ι → ℤ)
    (ha : ∀ i, a i ≠ 0) (hr : ∃ i, 0 < r i) (hA : ∑ i, (r i : ℤ) * a i = 0) :
    ∃ i j, i ≠ j ∧ 0 < r i ∧ 0 < r j := by
  obtain ⟨i, hi⟩ := hr
  by_contra hcon
  have hzero : ∀ k, k ≠ i → r k = 0 := by
    intro k hk
    by_contra hk0
    exact hcon ⟨i, k, Ne.symm hk, hi, Nat.pos_of_ne_zero hk0⟩
  have hsum : ∑ k, (r k : ℤ) * a k = (r i : ℤ) * a i := by
    apply Finset.sum_eq_single i
    · intro k _ hk
      simp [hzero k hk]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hsum] at hA
  have hri : (r i : ℤ) ≠ 0 := by exact_mod_cast hi.ne'
  exact mul_ne_zero hri (ha i) hA

/- Scope: sufficiency of the exceptional-order tests for an arbitrary finite row family.
The hypotheses are: natural weights, integer orders `a i` and `b i`, a rational
`0 < q < 1`, `q * a i ≤ b i` with at most one non-strict row, and two positively weighted
distinct indices when `A = 0`. The conclusion is `∑ r i * b i - 1 ≥ min 0 A`. -/
theorem pole_bound {ι : Type*} [Fintype ι] (r : ι → ℕ) (a b : ι → ℤ) (q : ℚ)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hb : ∀ i, q * (a i : ℚ) ≤ (b i : ℚ))
    (hstrict : ∀ i j, i ≠ j → q * (a i : ℚ) < (b i : ℚ) ∨ q * (a j : ℚ) < (b j : ℚ))
    (hA : ∑ i, (r i : ℤ) * a i = 0 → ∃ i j, i ≠ j ∧ 0 < r i ∧ 0 < r j) :
    min 0 (∑ i, (r i : ℤ) * a i) ≤ ∑ i, (r i : ℤ) * b i - 1 := by
  have hle := sum_le r a b q hb
  rcases lt_trichotomy (∑ i, (r i : ℤ) * a i) 0 with hneg | h0 | hpos
  · have hAq : (((∑ i, (r i : ℤ) * a i : ℤ)) : ℚ) < 0 := by exact_mod_cast hneg
    have h1 := mul_lt_mul_of_neg_right hq1 hAq
    have h2 : (((∑ i, (r i : ℤ) * a i : ℤ)) : ℚ) < (((∑ i, (r i : ℤ) * b i : ℤ)) : ℚ) := by
      linarith
    have h3 : (∑ i, (r i : ℤ) * a i) < ∑ i, (r i : ℤ) * b i := by exact_mod_cast h2
    have := min_le_right (0 : ℤ) (∑ i, (r i : ℤ) * a i)
    linarith
  · obtain ⟨i, j, hij, hri, hrj⟩ := hA h0
    have hlt : q * (((∑ i, (r i : ℤ) * a i : ℤ)) : ℚ) < (((∑ i, (r i : ℤ) * b i : ℤ)) : ℚ) := by
      rcases hstrict i j hij with h | h
      · exact sum_lt r a b q hb i hri h
      · exact sum_lt r a b q hb j hrj h
    have hA0q : (((∑ i, (r i : ℤ) * a i : ℤ)) : ℚ) = 0 := by exact_mod_cast h0
    rw [hA0q, mul_zero] at hlt
    have h3 : (0 : ℤ) < ∑ i, (r i : ℤ) * b i := by exact_mod_cast hlt
    have := min_le_left (0 : ℤ) (∑ i, (r i : ℤ) * a i)
    linarith
  · have hAq : (0 : ℚ) < (((∑ i, (r i : ℤ) * a i : ℤ)) : ℚ) := by exact_mod_cast hpos
    have h1 := mul_pos hq0 hAq
    have h2 : (0 : ℚ) < (((∑ i, (r i : ℤ) * b i : ℤ)) : ℚ) := by linarith
    have h3 : (0 : ℤ) < ∑ i, (r i : ℤ) * b i := by exact_mod_cast h2
    have := min_le_left (0 : ℤ) (∑ i, (r i : ℤ) * a i)
    linarith

end WallValuation

#print axioms WallValuation.pole_bound
#print axioms WallValuation.two_pos_weights
#print axioms WallValuation.floor_succ_le
