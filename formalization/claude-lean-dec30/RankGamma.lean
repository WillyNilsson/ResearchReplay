import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# RankGamma

This is an elementary formal-series model of the gamma coefficient obstruction (4).

* Formal power series over a commutative ring `R` are modelled as sequences `ℕ → R`.
  Multiplication is the Cauchy convolution `conv`, and the unit series is `one`.
* `inverse_unique` covers `Γ(0) = 1`, `Γ * Q = 1` and `Γ * B = 1`, and gives `B = Q`.
* `gamma_obstruction` covers the case where `Q` is a polynomial supported on indices `≤ s`.
  Then `B k ≠ 0` forces `k ≤ s`.
* `one_sub_mul_geom_sum_of_pow_eq_zero` shows that `x ^ n = 0` makes `1 - x` invertible.
  The explicit inverse is the geometric sum `∑_{i<n} x^i`.
* `filtration_prod_eq_zero` concerns a multiplicative filtration vanishing at level `n`.
  A product of `n` classes of filtration `≥ 1` (rank-zero classes) is zero.
  `isUnit_one_add_of_mem_filtration` applies this to `B(0) - 1`, so `B(0)` is a unit.

Not formalized: the substitution `z ↦ z/(1-z)` with clearing of powers of `1 - z`.
That is the passage from (2) to (4) in the manuscript.
In this file it is replaced by an explicit hypothesis.
The hypothesis says that the cleared series `Γ` has a polynomial right inverse `Q` of degree `≤ s`.
The geometric input, the K-theory and the rank quotient are also outside this file.
These are the splitting, the projection formula and the quotient `K̄`.
-/

namespace RankGamma

open Finset

variable {R : Type*} [CommRing R]

/-- Cauchy convolution of sequences (formal power series product). -/
def conv (f g : ℕ → R) : ℕ → R :=
  fun n => ∑ i ∈ Finset.range (n + 1), f (n - i) * g i

/-- The unit formal series `1`. -/
def one : ℕ → R := fun n => if n = 0 then 1 else 0

/-- Uniqueness of formal inverses. Take `Γ 0 = 1` with `Γ * B = 1` and `Γ * Q = 1`.
Then `B = Q`. -/
theorem inverse_unique (Γ B Q : ℕ → R) (hΓ0 : Γ 0 = 1)
    (hB : conv Γ B = one) (hQ : conv Γ Q = one) : B = Q := by
  funext n
  refine Nat.strong_induction_on n ?_
  intro n ih
  have h1 : conv Γ B n = conv Γ Q n := by rw [hB, hQ]
  simp only [conv] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, hΓ0,
    one_mul, one_mul] at h1
  have h2 : ∑ i ∈ Finset.range n, Γ (n - i) * B i
      = ∑ i ∈ Finset.range n, Γ (n - i) * Q i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih i (Finset.mem_range.mp hi)]
  rw [h2] at h1
  exact add_left_cancel h1

/-- Gamma coefficient obstruction (formal model).
Let `Γ(0) = 1` and let `Q` be a polynomial supported on indices `≤ s` with `Γ * Q = 1`.
Then any formal inverse `B` of `Γ` equals `Q`, and `B k ≠ 0` forces `k ≤ s`. -/
theorem gamma_obstruction (Γ B Q : ℕ → R) (s : ℕ) (hΓ0 : Γ 0 = 1)
    (hQs : ∀ k, s < k → Q k = 0)
    (hQ : conv Γ Q = one) (hB : conv Γ B = one) :
    B = Q ∧ ∀ k, B k ≠ 0 → k ≤ s := by
  have hBQ := inverse_unique Γ B Q hΓ0 hB hQ
  refine ⟨hBQ, ?_⟩
  intro k hk
  rw [hBQ] at hk
  by_contra h
  exact hk (hQs k (not_le.mp h))

/-- Geometric sum identity: `(1 - x) * ∑_{i<n} x^i = 1 - x^n`. -/
theorem one_sub_mul_geom_sum (x : R) (n : ℕ) :
    (1 - x) * ∑ i ∈ Finset.range n, x ^ i = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- If `x ^ n = 0`, then `1 - x` has the explicit inverse `∑_{i<n} x^i`. -/
theorem one_sub_mul_geom_sum_of_pow_eq_zero (x : R) (n : ℕ) (hx : x ^ n = 0) :
    (1 - x) * ∑ i ∈ Finset.range n, x ^ i = 1 := by
  rw [one_sub_mul_geom_sum, hx, sub_zero]

theorem isUnit_one_sub_of_pow_eq_zero (x : R) (n : ℕ) (hx : x ^ n = 0) :
    IsUnit (1 - x) := by
  have h := one_sub_mul_geom_sum_of_pow_eq_zero x n hx
  exact ⟨⟨1 - x, ∑ i ∈ Finset.range n, x ^ i, h, by rw [mul_comm]; exact h⟩, rfl⟩

/-- In a multiplicative filtration, a product of `k` elements of level `1` has level `k`. -/
theorem filtration_prod_mem (F : ℕ → Set R) (h1 : (1 : R) ∈ F 0)
    (hmul : ∀ (i j : ℕ) (a b : R), a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    (a : ℕ → R) (ha : ∀ i, a i ∈ F 1) :
    ∀ k, (∏ i ∈ Finset.range k, a i) ∈ F k := by
  intro k
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    exact h1
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact hmul k 1 _ _ ih (ha k)

/-- Take a multiplicative filtration with `F n = 0`.
A product of `n` rank-zero classes (level `≥ 1`) is zero. -/
theorem filtration_prod_eq_zero (F : ℕ → Set R) (h1 : (1 : R) ∈ F 0)
    (hmul : ∀ (i j : ℕ) (a b : R), a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    (n : ℕ) (hn : ∀ y ∈ F n, y = 0)
    (a : ℕ → R) (ha : ∀ i, a i ∈ F 1) :
    ∏ i ∈ Finset.range n, a i = 0 :=
  hn _ (filtration_prod_mem F h1 hmul a ha n)

/-- Unit assertion. Let `x = B(0) - 1` be a rank-zero class in a filtration vanishing at `n`.
Then `1 + x` is a unit. -/
theorem isUnit_one_add_of_mem_filtration (F : ℕ → Set R) (h1 : (1 : R) ∈ F 0)
    (hmul : ∀ (i j : ℕ) (a b : R), a ∈ F i → b ∈ F j → a * b ∈ F (i + j))
    (n : ℕ) (hn : ∀ y ∈ F n, y = 0) (x : R) (hx : x ∈ F 1) :
    IsUnit (1 + x) := by
  have hp : x ^ n = 0 := by
    have := filtration_prod_eq_zero F h1 hmul n hn (fun _ => x) (fun _ => hx)
    rwa [Finset.prod_const, Finset.card_range] at this
  have hq : (-x) ^ n = 0 := by rw [neg_pow, hp, mul_zero]
  have := isUnit_one_sub_of_pow_eq_zero (-x) n hq
  rwa [sub_neg_eq_add] at this

end RankGamma

-- Principal theorems: the gamma obstruction in the sequence model,
-- the nilpotent geometric inverse, and vanishing of filtered products.
#print axioms RankGamma.gamma_obstruction
#print axioms RankGamma.one_sub_mul_geom_sum_of_pow_eq_zero
#print axioms RankGamma.filtration_prod_eq_zero
#print axioms RankGamma.isUnit_one_add_of_mem_filtration
