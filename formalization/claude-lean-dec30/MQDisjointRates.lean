import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MQDisjointRates

open Finset
open scoped Classical

/-- The dyadic profile `f_A(n) = ∑_{i<n} (if i ∈ A then 2 else 1) * 2^i`. -/
noncomputable def f (A : Set ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, (if i ∈ A then 2 else 1) * 2 ^ i

lemma geom (i : ℕ) : ∑ j ∈ range i, (2:ℤ) ^ j = 2 ^ i - 1 := by
  induction i with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring

lemma lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    linarith

lemma castf (C : Set ℕ) (n : ℕ) :
    (f C n : ℤ) = ∑ j ∈ range n, (if j ∈ C then (2:ℤ) else 1) * 2 ^ j := by
  simp only [f, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]

/-- Partial sum domination: at an index `i ∈ A \ B` lying above some `j0 ∈ A \ B`,
`f_A(i+1) ≥ f_B(i+1) + 1 + 2·2^{j0}`. -/
theorem dominate (A B : Set ℕ) {j0 i : ℕ} (hji : j0 < i) (hA0 : j0 ∈ A) (hB0 : j0 ∉ B)
    (hA : i ∈ A) (hB : i ∉ B) :
    (f A (i+1) : ℤ) ≥ f B (i+1) + 1 + 2 * 2 ^ j0 := by
  have hd : ∀ n, (f A n : ℤ) - f B n = ∑ j ∈ range n,
      ((if j ∈ A then (2:ℤ) else 1) - (if j ∈ B then (2:ℤ) else 1)) * 2 ^ j := by
    intro n
    rw [castf, castf, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j _
    ring
  have hterm : ∀ j ∈ range i, -(2:ℤ) ^ j + (if j = j0 then 2 * 2 ^ j0 else 0) ≤
      ((if j ∈ A then (2:ℤ) else 1) - (if j ∈ B then (2:ℤ) else 1)) * 2 ^ j := by
    intro j _
    have hp : (0:ℤ) < 2 ^ j := pow_pos (by norm_num) j
    by_cases hj : j = j0
    · subst hj
      rw [if_pos rfl, if_pos hA0, if_neg hB0]
      linarith
    · rw [if_neg hj]
      split_ifs <;> linarith
  have hite : ∑ j ∈ range i, (if j = j0 then (2:ℤ) * 2 ^ j0 else 0) = 2 * 2 ^ j0 := by
    simp [Finset.mem_range, hji]
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_neg_distrib, geom, hite] at hsum
  have h1 := hd (i+1)
  rw [sum_range_succ, if_pos hA, if_neg hB] at h1
  linarith

lemma one_side (A B : Set ℕ) (hAB : (A \ B).Infinite) :
    ∀ K N : ℕ, ∃ n ≥ N, f A n > K + f B n := by
  intro K N
  obtain ⟨j0, hj0, hKj⟩ := hAB.exists_gt K
  obtain ⟨i, hi, hgt⟩ := hAB.exists_gt (max j0 N)
  have h1 := le_max_left j0 N
  have h2 := le_max_right j0 N
  refine ⟨i+1, by omega, ?_⟩
  have key := dominate A B (lt_of_le_of_lt h1 hgt) hj0.1 hj0.2 hi.1 hi.2
  have hK : (K:ℤ) < 2 ^ j0 := by exact_mod_cast (lt_trans hKj (lt_two_pow' j0))
  have : (K:ℤ) + f B (i+1) < f A (i+1) := by linarith
  show K + f B (i+1) < f A (i+1)
  exact_mod_cast this

/-- Exact dyadic incomparability: if `A \ B` and `B \ A` are both infinite then
for all `K N` there are `n ≥ N` with `f_A(n) > K + f_B(n)` and `m ≥ N` with
`f_B(m) > K + f_A(m)`. -/
theorem incomparable (A B : Set ℕ) (hAB : (A \ B).Infinite) (hBA : (B \ A).Infinite) :
    (∀ K N : ℕ, ∃ n ≥ N, f A n > K + f B n) ∧
    (∀ K N : ℕ, ∃ m ≥ N, f B m > K + f A m) :=
  ⟨one_side A B hAB, one_side B A hBA⟩

end MQDisjointRates

-- Scope: partial sum domination at an index of A \ B above another index of A \ B.
#print axioms MQDisjointRates.dominate
-- Scope: full two-sided dyadic incomparability lemma.
#print axioms MQDisjointRates.incomparable
