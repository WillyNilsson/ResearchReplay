import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CrossLayers

Scalar-entry version of the sparse-grid expansion in Section "Direct approximation
by layers". Indices are zero-based. The paper's `Δ_i = A_i - A_{i-1}` (`1 ≤ i ≤ N`)
corresponds here to `da a i = a (i+1) - a i` (`0 ≤ i < N`), with `a 0 = 0`
playing the role of `A_0 = 0`. The decay weight `r^i` (`0 < r ≤ 1`) is the
abstract form of `2^{-(i-1)w/(2N)}`.

The probabilistic construction of the sign matrices is not formalized.
-/

namespace CrossLayers

open Finset

/-- Finite difference (increment) of a sequence. -/
def da (a : ℕ → ℝ) (i : ℕ) : ℝ := a (i + 1) - a i

/-- Single telescoping: increments from a zero start sum to the final value. -/
theorem telescope (a : ℕ → ℝ) (h0 : a 0 = 0) (N : ℕ) :
    ∑ i ∈ range N, da a i = a N := by
  unfold da
  rw [Finset.sum_range_sub, h0, sub_zero]

-- Scope: double telescoping `a N * b N = ∑_{i,j<N} Δa_i Δb_j` for scalar sequences
-- starting at zero (the scalar-entry form of `X = ∑ Δ_i ⊗ Δ_j`).
theorem double_telescope (a b : ℕ → ℝ) (ha : a 0 = 0) (hb : b 0 = 0) (N : ℕ) :
    a N * b N = ∑ i ∈ range N, ∑ j ∈ range N, da a i * da b j := by
  rw [← telescope a ha N, ← telescope b hb N, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]

-- Scope: omitted-term bound. If every omitted product (pairs not satisfying `P`)
-- on the `N × N` grid has absolute value at most `ε ≥ 0`, then the error of the
-- truncated sum is at most `N^2 ε`.
theorem omitted_bound (a b : ℕ → ℝ) (N : ℕ) (P : ℕ → ℕ → Prop)
    [∀ i j, Decidable (P i j)] (ε : ℝ)
    (ha : a 0 = 0) (hb : b 0 = 0) (hε : 0 ≤ ε)
    (h : ∀ i < N, ∀ j < N, ¬ P i j → |da a i * da b j| ≤ ε) :
    |a N * b N - ∑ i ∈ range N, ∑ j ∈ range N,
        (if P i j then da a i * da b j else 0)| ≤ (N : ℝ) ^ 2 * ε := by
  rw [double_telescope a b ha hb N, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ range N, ∑ j ∈ range N,
        (da a i * da b j - (if P i j then da a i * da b j else 0))|
        ≤ ∑ i ∈ range N, |∑ j ∈ range N,
            (da a i * da b j - (if P i j then da a i * da b j else 0))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N,
            |da a i * da b j - (if P i j then da a i * da b j else 0)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N, ε := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro j hj
          by_cases hp : P i j
          · rw [if_pos hp, sub_self, abs_zero]
            exact hε
          · rw [if_neg hp, sub_zero]
            exact h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hp
    _ = (N : ℝ) ^ 2 * ε := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

-- Scope: decay of the omitted part. With increment bounds `|Δa_i| ≤ C r^i`,
-- `|Δb_j| ≤ D r^j`, `0 < r ≤ 1`, retaining exactly the pairs with `i + j < m`
-- gives error at most `N^2 · C · D · r^m`.
theorem omitted_decay (a b : ℕ → ℝ) (N m : ℕ) (C D r : ℝ)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ha : ∀ i, |da a i| ≤ C * r ^ i) (hb : ∀ j, |da b j| ≤ D * r ^ j) :
    |a N * b N - ∑ i ∈ range N, ∑ j ∈ range N,
        (if i + j < m then da a i * da b j else 0)|
      ≤ (N : ℝ) ^ 2 * (C * D * r ^ m) := by
  have hC : 0 ≤ C := by
    have h1 := ha 0
    rw [pow_zero, mul_one] at h1
    linarith [abs_nonneg (da a 0)]
  have hD : 0 ≤ D := by
    have h1 := hb 0
    rw [pow_zero, mul_one] at h1
    linarith [abs_nonneg (da b 0)]
  have hCD : 0 ≤ C * D := mul_nonneg hC hD
  have hε : 0 ≤ C * D * r ^ m := mul_nonneg hCD (pow_nonneg hr0.le m)
  refine omitted_bound a b N (fun i j => i + j < m) _ ha0 hb0 hε ?_
  intro i _ j _ hp
  have hij : m ≤ i + j := Nat.le_of_not_lt hp
  rw [abs_mul]
  calc
    |da a i| * |da b j| ≤ (C * r ^ i) * (D * r ^ j) :=
        mul_le_mul (ha i) (hb j) (abs_nonneg _)
          (mul_nonneg hC (pow_nonneg hr0.le i))
    _ = C * D * r ^ (i + j) := by rw [pow_add]; ring
    _ ≤ C * D * r ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 hij) hCD

end CrossLayers

#print axioms CrossLayers.double_telescope
#print axioms CrossLayers.omitted_bound
#print axioms CrossLayers.omitted_decay
