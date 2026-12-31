import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import RankDividedPower

/-!
# RankBinomialFirst

First nonzero difference identity for the Chern data of Section 8.

The setting is a commutative ring `R` with elements `x y z b` such that `x^2 = y^2 = 0`.
Put `a_i = (-1)^(q-i) * C(q,i)`. Then for `m ≤ q + 1`

  `∑_{i=0}^q ((x a_i + z i + b)^m - (y a_i + z i + b)^m)`

equals `0` for `m ≤ q` and `(q+1)! (x - y) z^q` for `m = q + 1`.
In particular it does not depend on the twist `b`.
No characteristic assumption is made.

The integer moment rule is imported from `RankDividedPower`.
-/

namespace RankBinomialFirst

open Finset

variable {R : Type*} [CommRing R]

/-- The coefficients `a_i = (-1)^(q-i) * C(q,i)`. -/
def a (q i : ℕ) : ℤ := (-1 : ℤ) ^ (q - i) * (q.choose i : ℤ)

/-- Binomial expansion with a square-zero element. -/
theorem pow_nil (x c w : R) (hx : x ^ 2 = 0) (n : ℕ) :
    (x * c + w) ^ (n + 1) = w ^ (n + 1) + ((n : R) + 1) * x * c * w ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero]; ring
  | succ n ih =>
    push_cast
    linear_combination (x * c + w) * ih + ((n : R) + 1) * c ^ 2 * w ^ n * hx

/-- The integer moment rule, cast into an arbitrary commutative ring. -/
theorem momentR (q k : ℕ) (hk : k ≤ q) :
    ∑ i ∈ range (q + 1), (a q i : R) * (i : R) ^ k
      = if k = q then (q.factorial : R) else 0 := by
  have hcast : ∑ i ∈ range (q + 1), (a q i : R) * (i : R) ^ k
      = ((∑ i ∈ range (q + 1), a q i * (i : ℤ) ^ k : ℤ) : R) := by
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [hcast]
  rcases lt_or_eq_of_le hk with h | h
  · have := RankDividedPower.moment_lt k q h
    simp only [a]
    rw [this, if_neg (Nat.ne_of_lt h), Int.cast_zero]
  · rw [h]
    simp only [a]
    rw [RankDividedPower.moment_eq q]
    simp

/-- The twisted moment `∑ a_i (z i + b)^n` for `n ≤ q`. -/
theorem twisted_moment (q n : ℕ) (hn : n ≤ q) (z b : R) :
    ∑ i ∈ range (q + 1), (a q i : R) * (z * (i : R) + b) ^ n
      = if n = q then (q.factorial : R) * z ^ q else 0 := by
  have step1 : ∀ i ∈ range (q + 1), (a q i : R) * (z * (i : R) + b) ^ n
      = ∑ k ∈ range (n + 1),
          (z ^ k * b ^ (n - k) * (n.choose k : R)) * ((a q i : R) * (i : R) ^ k) := by
    intro i _
    rw [add_pow, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [sum_congr rfl step1, sum_comm]
  have step2 : ∀ k ∈ range (n + 1),
      ∑ i ∈ range (q + 1),
          (z ^ k * b ^ (n - k) * (n.choose k : R)) * ((a q i : R) * (i : R) ^ k)
        = if k = q then z ^ k * b ^ (n - k) * (n.choose k : R) * (q.factorial : R)
          else 0 := by
    intro k hk
    have hkq : k ≤ q := by
      have := mem_range.mp hk
      omega
    rw [← Finset.mul_sum, momentR q k hkq]
    split_ifs <;> ring
  rw [sum_congr rfl step2]
  simp only [Finset.sum_ite_eq']
  by_cases hnq : n = q
  · subst hnq
    rw [if_pos (mem_range.mpr (Nat.lt_succ_self _)), if_pos rfl, Nat.sub_self, pow_zero,
      Nat.choose_self, Nat.cast_one]
    ring
  · rw [if_neg hnq, if_neg]
    rw [mem_range]
    omega

-- Scope: the first nonzero difference identity of Section 8, in any commutative ring
-- (no characteristic assumption), with x^2 = y^2 = 0 and a_i = (-1)^(q-i) C(q,i):
-- for every m ≤ q+1 the sum ∑_{i=0}^q ((x a_i + z i + b)^m - (y a_i + z i + b)^m)
-- vanishes for m ≤ q and equals (q+1)! (x - y) z^q for m = q+1, for any twist b.
theorem first_difference (x y z b : R) (hx : x ^ 2 = 0) (hy : y ^ 2 = 0)
    (q m : ℕ) (hm : m ≤ q + 1) :
    ∑ i ∈ range (q + 1),
        ((x * (a q i : R) + z * (i : R) + b) ^ m - (y * (a q i : R) + z * (i : R) + b) ^ m)
      = if m = q + 1 then ((q + 1).factorial : R) * (x - y) * z ^ q else 0 := by
  cases m with
  | zero =>
    rw [if_neg (by omega)]
    simp
  | succ n =>
    have hn : n ≤ q := by omega
    have hterm : ∀ i ∈ range (q + 1),
        (x * (a q i : R) + z * (i : R) + b) ^ (n + 1)
          - (y * (a q i : R) + z * (i : R) + b) ^ (n + 1)
        = ((n : R) + 1) * (x - y) * ((a q i : R) * (z * (i : R) + b) ^ n) := by
      intro i _
      have h1 := pow_nil x (a q i : R) (z * (i : R) + b) hx n
      have h2 := pow_nil y (a q i : R) (z * (i : R) + b) hy n
      have e1 : x * (a q i : R) + z * (i : R) + b = x * (a q i : R) + (z * (i : R) + b) := by
        ring
      have e2 : y * (a q i : R) + z * (i : R) + b = y * (a q i : R) + (z * (i : R) + b) := by
        ring
      rw [e1, e2, h1, h2]
      ring
    rw [sum_congr rfl hterm, ← Finset.mul_sum, twisted_moment q n hn z b]
    by_cases hnq : n = q
    · subst hnq
      rw [if_pos rfl, if_pos rfl, Nat.factorial_succ]
      push_cast
      ring
    · rw [if_neg hnq, if_neg (by omega)]
      ring

end RankBinomialFirst

#print axioms RankBinomialFirst.first_difference
