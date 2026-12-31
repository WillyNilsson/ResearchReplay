-- Module CentreConvolution: the dimension polynomial for all N ≥ 1 over ℚ, from the two-sum formula.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CentreConvolution

/-- Sum of squares of a quadratic in `a` over `a = 0, …, n`, written with the
classical power sums of exponents 0 to 4. Proved by induction on `n`. -/
lemma sq_sum (c d e : ℚ) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), (c + d * (a : ℚ) + e * (a : ℚ) ^ 2) ^ 2
      = c ^ 2 * ((n : ℚ) + 1)
        + 2 * c * d * ((n : ℚ) * (n + 1) / 2)
        + (d ^ 2 + 2 * c * e) * ((n : ℚ) * (n + 1) * (2 * n + 1) / 6)
        + 2 * d * e * ((n : ℚ) ^ 2 * (n + 1) ^ 2 / 4)
        + e ^ 2 * ((n : ℚ) * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/- Scope: `S a b` stands for the inner double sum `∑_{i,j} d_{ij}(a) d_{ji}(b)`.
The only assumption is its stated closed form for `a + b = N`. This form is the
Riemann–Roch input from the manuscript and is taken as a hypothesis. The theorem
shows that `D_N = (N/2) ∑_{a=0}^N S a (N-a)` equals the polynomial of the main
theorem, for every `N ≥ 1`. -/
theorem centre_dim (N : ℕ) (hN : 1 ≤ N) (S : ℕ → ℕ → ℚ)
    (hS : ∀ a b : ℕ, a + b = N →
      S a b = (4 * (1 + 2 * (a : ℚ)) * (1 + 2 * (b : ℚ)) - 2) ^ 2
        - (if a = 0 then 4 * (1 + 2 * (b : ℚ)) ^ 2 else 0)
        - (if b = 0 then 4 * (1 + 2 * (a : ℚ)) ^ 2 else 0)) :
    ((N : ℚ) / 2) * ∑ a ∈ Finset.range (N + 1), S a (N - a)
      = 2 * (N : ℚ) / 15
        * (32 * N ^ 5 + 160 * N ^ 4 + 280 * N ^ 3 + 80 * N ^ 2 - 57 * N - 15) := by
  have key : ∀ a ∈ Finset.range (N + 1), S a (N - a)
      = (8 * (N : ℚ) + 2 + 16 * N * a + (-16) * (a : ℚ) ^ 2) ^ 2
        - (if a = 0 then 4 * (1 + 2 * (N : ℚ)) ^ 2 else 0)
        - (if a = N then 4 * (1 + 2 * (N : ℚ)) ^ 2 else 0) := by
    intro a ha
    have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [hS a (N - a) (Nat.add_sub_cancel' haN)]
    have hc : ((N - a : ℕ) : ℚ) = (N : ℚ) - a := Nat.cast_sub haN
    rw [hc]
    have h1 : (if a = 0 then 4 * (1 + 2 * ((N : ℚ) - a)) ^ 2 else 0)
        = (if a = 0 then 4 * (1 + 2 * (N : ℚ)) ^ 2 else 0) := by
      split_ifs with h
      · subst h; simp
      · rfl
    have h2 : (if N - a = 0 then 4 * (1 + 2 * (a : ℚ)) ^ 2 else (0 : ℚ))
        = (if a = N then 4 * (1 + 2 * (N : ℚ)) ^ 2 else 0) := by
      by_cases h : a = N
      · subst h; simp
      · have : N - a ≠ 0 := by omega
        rw [if_neg this, if_neg h]
    rw [h1, h2]
    ring
  have h0 : 0 ∈ Finset.range (N + 1) := by simp
  have hNm : N ∈ Finset.range (N + 1) := by simp
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', h0, hNm, ↓reduceIte]
  rw [sq_sum (8 * (N : ℚ) + 2) (16 * N) (-16) N]
  ring

end CentreConvolution

#print axioms CentreConvolution.centre_dim
