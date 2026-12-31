import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MarkovPosterior

Finite, purely algebraic versions of the posterior estimates in the excerpt.
Conditional expectations are modelled on one coarse cell by a finite
probability vector `w i` of subcells with finer posteriors `q i ∈ [0,1]`.
The coarse posterior is `p = ∑ w i * q i`.

This file proves:
* the finite Hellinger identity and inequality on one cell;
* its sum over weighted coarse cells;
* `p ≤ 2 q + 2 (√p - √q)^2`;
* the dyadic telescope with offset four (`16 m = 2^(k+4)` for `m = 2^k`).

The measure-theoretic passage from general sigma-algebras to this finite
model is not formalized here.
-/

namespace MarkovPosterior

open Finset

/-- Hellinger identity and inequality on one coarse cell. -/
theorem hellinger_cell {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (p : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∀ i ∈ s, q i ≤ 1)
    (hp : p = ∑ i ∈ s, w i * q i) :
    ∑ i ∈ s, w i * (Real.sqrt p - Real.sqrt (q i)) ^ 2
        = 2 * Real.sqrt p * (Real.sqrt p - ∑ i ∈ s, w i * Real.sqrt (q i)) ∧
    2 * Real.sqrt p * (Real.sqrt p - ∑ i ∈ s, w i * Real.sqrt (q i))
        ≤ 2 * (Real.sqrt p - ∑ i ∈ s, w i * Real.sqrt (q i)) := by
  have hp0 : 0 ≤ p := by
    rw [hp]; exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hq0 i hi))
  have hp1 : p ≤ 1 := by
    rw [hp, ← hsum]
    exact Finset.sum_le_sum (fun i hi => mul_le_of_le_one_right (hw i hi) (hq1 i hi))
  have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have key : ∀ i ∈ s, w i * (Real.sqrt p - Real.sqrt (q i)) ^ 2
      = w i * p - 2 * Real.sqrt p * (w i * Real.sqrt (q i)) + w i * q i := by
    intro i hi
    have h2 : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (hq0 i hi)
    linear_combination (w i) * hsp + (w i) * h2
  have hA : ∑ i ∈ s, w i * p = p := by rw [← Finset.sum_mul, hsum, one_mul]
  have hB : ∑ i ∈ s, 2 * Real.sqrt p * (w i * Real.sqrt (q i))
      = 2 * Real.sqrt p * ∑ i ∈ s, w i * Real.sqrt (q i) := by
    rw [Finset.mul_sum]
  have hC : ∑ i ∈ s, w i * q i = p := hp.symm
  have hid : ∑ i ∈ s, w i * (Real.sqrt p - Real.sqrt (q i)) ^ 2
      = 2 * Real.sqrt p * (Real.sqrt p - ∑ i ∈ s, w i * Real.sqrt (q i)) := by
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA, hB, hC]
    linear_combination (-2) * hsp
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ ∑ i ∈ s, w i * (Real.sqrt p - Real.sqrt (q i)) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  rw [hid] at hnn
  have hdiff : 0 ≤ Real.sqrt p - ∑ i ∈ s, w i * Real.sqrt (q i) := by
    rcases hp0.eq_or_lt with h | h
    · have hz : ∀ i ∈ s, w i * q i = 0 := by
        have h0 : ∑ i ∈ s, w i * q i = 0 := by rw [← hp]; exact h.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun i hi => mul_nonneg (hw i hi) (hq0 i hi))).mp h0
      have hS : ∑ i ∈ s, w i * Real.sqrt (q i) = 0 := Finset.sum_eq_zero (fun i hi => by
        rcases mul_eq_zero.mp (hz i hi) with h' | h'
        · rw [h', zero_mul]
        · rw [h', Real.sqrt_zero, mul_zero])
      rw [hS, ← h, Real.sqrt_zero]
      norm_num
    · have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr h
      nlinarith
  have hs1 : Real.sqrt p ≤ 1 := by
    have := Real.sqrt_le_sqrt hp1
    rwa [Real.sqrt_one] at this
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hdiff]

/-- Summation of the one-cell inequality over weighted coarse cells. -/
theorem hellinger_cells {κ ι : Type*} (c : Finset κ) (s : κ → Finset ι)
    (v : κ → ℝ) (w q : κ → ι → ℝ) (p : κ → ℝ)
    (hv : ∀ k ∈ c, 0 ≤ v k)
    (hw : ∀ k ∈ c, ∀ i ∈ s k, 0 ≤ w k i) (hsum : ∀ k ∈ c, ∑ i ∈ s k, w k i = 1)
    (hq0 : ∀ k ∈ c, ∀ i ∈ s k, 0 ≤ q k i) (hq1 : ∀ k ∈ c, ∀ i ∈ s k, q k i ≤ 1)
    (hp : ∀ k ∈ c, p k = ∑ i ∈ s k, w k i * q k i) :
    ∑ k ∈ c, v k * ∑ i ∈ s k, w k i * (Real.sqrt (p k) - Real.sqrt (q k i)) ^ 2
      ≤ 2 * (∑ k ∈ c, v k * Real.sqrt (p k)
              - ∑ k ∈ c, v k * ∑ i ∈ s k, w k i * Real.sqrt (q k i)) := by
  have e : ∀ k ∈ c, v k * (2 * (Real.sqrt (p k) - ∑ i ∈ s k, w k i * Real.sqrt (q k i)))
      = 2 * (v k * Real.sqrt (p k)) - 2 * (v k * ∑ i ∈ s k, w k i * Real.sqrt (q k i)) :=
    fun k _ => by ring
  calc ∑ k ∈ c, v k * ∑ i ∈ s k, w k i * (Real.sqrt (p k) - Real.sqrt (q k i)) ^ 2
      ≤ ∑ k ∈ c, v k * (2 * (Real.sqrt (p k) - ∑ i ∈ s k, w k i * Real.sqrt (q k i))) := by
        refine Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left ?_ (hv k hk))
        have h := hellinger_cell (s k) (w k) (q k) (p k) (hw k hk) (hsum k hk)
          (hq0 k hk) (hq1 k hk) (hp k hk)
        exact h.1.le.trans h.2
    _ = 2 * (∑ k ∈ c, v k * Real.sqrt (p k)
              - ∑ k ∈ c, v k * ∑ i ∈ s k, w k i * Real.sqrt (q k i)) := by
        rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-- `p ≤ 2q + 2(√p - √q)^2` for nonnegative `p, q`. -/
theorem le_two_q_add (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p ≤ 2 * q + 2 * (Real.sqrt p - Real.sqrt q) ^ 2 := by
  have h1 := Real.sq_sqrt hp
  have h2 := Real.sq_sqrt hq
  nlinarith [sq_nonneg (Real.sqrt p - 2 * Real.sqrt q)]

/-- Exact telescoping with offset four. -/
theorem telescope4 (b : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (b k - b (k + 4))
      = b 0 + b 1 + b 2 + b 3 - (b N + b (N + 1) + b (N + 2) + b (N + 3)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : N + 1 + 1 = N + 2 := by omega
    have e2 : N + 1 + 2 = N + 3 := by omega
    have e3 : N + 1 + 3 = N + 4 := by omega
    rw [e1, e2, e3]
    ring

/-- Dyadic telescope: for a `[0,1]`-valued sequence `φ`, summing
`φ(m) - φ(16 m)` over `m = 2^k`, `k < N`, gives at most `4`.
(Monotonicity is not needed for this upper bound.) -/
theorem dyadic_telescope (φ : ℕ → ℝ) (h0 : ∀ n, 0 ≤ φ n) (h1 : ∀ n, φ n ≤ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (φ (2 ^ k) - φ (16 * 2 ^ k)) ≤ 4 := by
  have e : ∀ k : ℕ, φ (16 * 2 ^ k) = φ (2 ^ (k + 4)) := fun k => by
    congr 1
    rw [pow_add]
    ring
  have hs : ∑ k ∈ Finset.range N, (φ (2 ^ k) - φ (16 * 2 ^ k))
      = ∑ k ∈ Finset.range N, (φ (2 ^ k) - φ (2 ^ (k + 4))) :=
    Finset.sum_congr rfl (fun k _ => by rw [e k])
  have ht : ∑ k ∈ Finset.range N, (φ (2 ^ k) - φ (2 ^ (k + 4)))
      = φ (2 ^ 0) + φ (2 ^ 1) + φ (2 ^ 2) + φ (2 ^ 3)
        - (φ (2 ^ N) + φ (2 ^ (N + 1)) + φ (2 ^ (N + 2)) + φ (2 ^ (N + 3))) :=
    telescope4 (fun k => φ (2 ^ k)) N
  rw [hs, ht]
  linarith [h1 (2 ^ 0), h1 (2 ^ 1), h1 (2 ^ 2), h1 (2 ^ 3),
    h0 (2 ^ N), h0 (2 ^ (N + 1)), h0 (2 ^ (N + 2)), h0 (2 ^ (N + 3))]

end MarkovPosterior

-- Scope: one-cell finite Hellinger identity and inequality.
#print axioms MarkovPosterior.hellinger_cell
-- Scope: sum over weighted coarse cells.
#print axioms MarkovPosterior.hellinger_cells
-- Scope: p ≤ 2q + 2(√p-√q)^2.
#print axioms MarkovPosterior.le_two_q_add
-- Scope: dyadic telescope with offset four.
#print axioms MarkovPosterior.dyadic_telescope
