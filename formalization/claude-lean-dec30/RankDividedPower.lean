import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RankDividedPower

The integer finite-difference moment rule behind the coefficients
`a_i = (-1)^(q-i) * C(q,i)` of Section 8:

  `∑_{i=0}^q (-1)^(q-i) C(q,i) (x+i)^m = 0` for `m < q`, and `= q!` for `m = q`,

for every integer `x`. The case `x = 0` is the unshifted moment rule. The case
`q = 0` is included, with the convention `0^0 = 1`, so the sum is `1 = 0!`.
-/

namespace RankDividedPower

open Finset

/-- The shifted finite-difference moment `Δ^q [(x + ·)^m]` evaluated at `0`. -/
def S (q m : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - i) * (q.choose i : ℤ) * (x + (i : ℤ)) ^ m

/-- Finite-difference recursion: `S (q+1) m x = S q m (x+1) - S q m x`. -/
theorem shift (q m : ℕ) (x : ℤ) : S (q + 1) m x = S q m (x + 1) - S q m x := by
  have hA : S (q + 1) m x =
      ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q + 1 - (i + 1)) * ((q + 1).choose (i + 1) : ℤ)
          * (x + ((i + 1 : ℕ) : ℤ)) ^ m
        + (-1 : ℤ) ^ (q + 1 - 0) * ((q + 1).choose 0 : ℤ) * (x + ((0 : ℕ) : ℤ)) ^ m := by
    rw [S, Finset.sum_range_succ']
  have hsplit :
      ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q + 1 - (i + 1)) * ((q + 1).choose (i + 1) : ℤ)
          * (x + ((i + 1 : ℕ) : ℤ)) ^ m
        = S q m (x + 1) + ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - i)
            * (q.choose (i + 1) : ℤ) * (x + ((i + 1 : ℕ) : ℤ)) ^ m := by
    rw [S, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hc : (q + 1).choose (i + 1) = q.choose i + q.choose (i + 1) := Nat.choose_succ_succ q i
    have he : q + 1 - (i + 1) = q - i := by omega
    rw [hc, he]
    push_cast
    ring
  have h1 : ∑ i ∈ Finset.range q, (-1 : ℤ) ^ (q - i) * (q.choose (i + 1) : ℤ)
        * (x + ((i + 1 : ℕ) : ℤ)) ^ m
      = -∑ i ∈ Finset.range q, (-1 : ℤ) ^ (q - (i + 1)) * (q.choose (i + 1) : ℤ)
        * (x + ((i + 1 : ℕ) : ℤ)) ^ m := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < q := Finset.mem_range.mp hi
    have : q - i = (q - (i + 1)) + 1 := by omega
    rw [this, pow_succ]
    ring
  have hBsplit : ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - i)
        * (q.choose (i + 1) : ℤ) * (x + ((i + 1 : ℕ) : ℤ)) ^ m
      = ∑ i ∈ Finset.range q, (-1 : ℤ) ^ (q - i) * (q.choose (i + 1) : ℤ)
          * (x + ((i + 1 : ℕ) : ℤ)) ^ m
        + (-1 : ℤ) ^ (q - q) * (q.choose (q + 1) : ℤ) * (x + ((q + 1 : ℕ) : ℤ)) ^ m := by
    rw [Finset.sum_range_succ]
  have hz : (-1 : ℤ) ^ (q - q) * (q.choose (q + 1) : ℤ) * (x + ((q + 1 : ℕ) : ℤ)) ^ m = 0 := by
    rw [Nat.choose_succ_self]
    simp
  have hS : S q m x =
      ∑ i ∈ Finset.range q, (-1 : ℤ) ^ (q - (i + 1)) * (q.choose (i + 1) : ℤ)
          * (x + ((i + 1 : ℕ) : ℤ)) ^ m
        + (-1 : ℤ) ^ (q - 0) * (q.choose 0 : ℤ) * (x + ((0 : ℕ) : ℤ)) ^ m := by
    rw [S, Finset.sum_range_succ']
  have h0' : (-1 : ℤ) ^ (q - 0) * (q.choose 0 : ℤ) * (x + ((0 : ℕ) : ℤ)) ^ m
      = (-1 : ℤ) ^ q * x ^ m := by
    simp
  have h0 : (-1 : ℤ) ^ (q + 1 - 0) * ((q + 1).choose 0 : ℤ) * (x + ((0 : ℕ) : ℤ)) ^ m
      = -((-1 : ℤ) ^ q * x ^ m) := by
    rw [Nat.sub_zero, Nat.choose_zero_right, pow_succ]
    push_cast
    ring
  linarith [hA, hsplit, h1, hBsplit, hz, hS, h0', h0]

/-- Binomial expansion of the difference: `S q m (x+1) - S q m x = ∑_{k<m} C(m,k) S q k x`. -/
theorem diff_eq_sum (q m : ℕ) (x : ℤ) :
    S q m (x + 1) - S q m x = ∑ k ∈ Finset.range m, (m.choose k : ℤ) * S q k x := by
  simp only [S]
  rw [← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hp : (x + (i : ℤ) + 1) ^ m =
      ∑ k ∈ Finset.range m, (x + (i : ℤ)) ^ k * (m.choose k : ℤ) + (x + (i : ℤ)) ^ m := by
    rw [add_pow (x + (i : ℤ)) 1 m, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  have hx : x + 1 + (i : ℤ) = x + (i : ℤ) + 1 := by ring
  have e : ∀ a b : ℤ, a + b - b = a := fun a b => by ring
  rw [hx, hp, mul_add, Finset.mul_sum, e]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem S_succ (q m : ℕ) (x : ℤ) :
    S (q + 1) m x = ∑ k ∈ Finset.range m, (m.choose k : ℤ) * S q k x := by
  rw [shift, diff_eq_sum]

/-- Core statement: for `m ≤ q` and every integer `x`, the shifted moment is
`q!` if `m = q` and `0` otherwise (including `q = 0`). -/
theorem S_eq (q : ℕ) : ∀ m, m ≤ q → ∀ x : ℤ, S q m x = if m = q then (q.factorial : ℤ) else 0 := by
  induction q with
  | zero =>
    intro m hm x
    have : m = 0 := by omega
    subst this
    simp [S]
  | succ q ih =>
    intro m hm x
    rw [S_succ]
    have hterm : ∀ k ∈ Finset.range m, (m.choose k : ℤ) * S q k x
        = if k = q then (m.choose k : ℤ) * (q.factorial : ℤ) else 0 := by
      intro k hk
      have hk' : k ≤ q := by
        have := Finset.mem_range.mp hk
        omega
      rw [ih k hk' x]
      by_cases h : k = q
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq']
    by_cases hmq : m = q + 1
    · subst hmq
      have h1 : q ∈ Finset.range (q + 1) := Finset.mem_range.mpr (Nat.lt_succ_self q)
      rw [if_pos h1, if_pos (rfl : q + 1 = q + 1), Nat.choose_succ_self_right, Nat.factorial_succ]
      push_cast
      ring
    · have h1 : q ∉ Finset.range m := by
        rw [Finset.mem_range]
        omega
      rw [if_neg h1, if_neg hmq]

-- Scope: shifted moment rule, all integers x, all m ≤ q (q = 0 included):
-- ∑ (-1)^(q-i) C(q,i) (x+i)^m = q! if m = q, and 0 otherwise.
theorem shifted_moment (q m : ℕ) (hm : m ≤ q) (x : ℤ) :
    ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - i) * (q.choose i : ℤ) * (x + (i : ℤ)) ^ m
      = if m = q then (q.factorial : ℤ) else 0 :=
  S_eq q m hm x

-- Scope: unshifted moment rule, vanishing below the top degree (m < q).
theorem moment_lt (m q : ℕ) (h : m < q) :
    ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - i) * (q.choose i : ℤ) * (i : ℤ) ^ m = 0 := by
  have := S_eq q m h.le 0
  simp only [S, zero_add] at this
  rw [this, if_neg (Nat.ne_of_lt h)]

-- Scope: unshifted moment rule, top degree m = q gives q! (q = 0 gives 1 with 0^0 = 1).
theorem moment_eq (q : ℕ) :
    ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - i) * (q.choose i : ℤ) * (i : ℤ) ^ q
      = (q.factorial : ℤ) := by
  have := S_eq q q le_rfl 0
  simp only [S, zero_add] at this
  rw [this]
  simp

-- Scope: twisting by a line (shift by any integer x) preserves the top moment.
theorem twist_preserves_top (q : ℕ) (x : ℤ) :
    ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - i) * (q.choose i : ℤ) * (x + (i : ℤ)) ^ q
      = ∑ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (q - i) * (q.choose i : ℤ) * (i : ℤ) ^ q := by
  rw [moment_eq]
  have := S_eq q q le_rfl x
  rw [S, if_pos rfl] at this
  exact this

end RankDividedPower

#print axioms RankDividedPower.shifted_moment
#print axioms RankDividedPower.moment_lt
#print axioms RankDividedPower.moment_eq
#print axioms RankDividedPower.twist_preserves_top
