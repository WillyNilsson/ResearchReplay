import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset

namespace SuffixMoments

/-!
Lists are modelled as functions `x : ℕ → ℝ`; a list "at order `n`" uses the
index set `0 ≤ j ≤ n`, i.e. `range (n+1)`.  The next list `y` uses the index
set `range (n+2)` and its added endpoint `y (n+1)` is zero.  A flip set
`F : Finset ℕ` specifies which indices jump.
-/

/-- `a_j = 1 - x_j` on flips, and `0` off flips. -/
noncomputable def flipA (x : ℕ → ℝ) (F : Finset ℕ) (i : ℕ) : ℝ :=
  if i ∈ F then 1 - x i else 0

/-- `J_n = 2 ∑_{j ∈ F, j ≤ n} a_j`. -/
noncomputable def J (x : ℕ → ℝ) (F : Finset ℕ) (n : ℕ) : ℝ :=
  2 * ∑ i ∈ range (n+1), flipA x F i

/-- `V_n = ∑_{j ∈ F, j ≤ n} a_j^3`. -/
noncomputable def V (x : ℕ → ℝ) (F : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), flipA x F i ^ 3

/-- `D_n = -∑_{j ≤ n} x_j`. -/
noncomputable def D (x : ℕ → ℝ) (n : ℕ) : ℝ := -∑ i ∈ range (n+1), x i

/-- `S_n = ∑_{j ≤ n} x_j^2`. -/
noncomputable def S (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), x i ^ 2

/-- `T_n = ∑_{j ≤ n} x_j^3`. -/
noncomputable def T (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), x i ^ 3

/-- `B_n = D_n^2 + 2 T_n - (n-3) S_n`. -/
noncomputable def B (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  D x n ^ 2 + 2 * T x n - ((n:ℝ) - 3) * S x n

/-- One step: `y_i = 1 - x_i` on flips, `y_i = x_i - 1` off flips (for `i ≤ n`),
and the added endpoint `y_{n+1}` is zero. -/
structure IsStep (x y : ℕ → ℝ) (F : Finset ℕ) (n : ℕ) : Prop where
  flip : ∀ i ≤ n, y i = if i ∈ F then 1 - x i else x i - 1
  endpoint : y (n+1) = 0

variable {x y : ℕ → ℝ} {F : Finset ℕ} {n : ℕ}

lemma step_point (h : ∀ i ≤ n, y i = if i ∈ F then 1 - x i else x i - 1) :
    ∀ i ∈ range (n+1), y i = x i - 1 + 2 * flipA x F i := by
  intro i hi
  rw [h i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  unfold flipA
  split_ifs <;> ring

lemma sum_one_range (n : ℕ) : ∑ i ∈ range (n+1), (1:ℝ) = (n:ℝ) + 1 := by
  simp

/-- First moment identity: `D_{n+1} = D_n + n + 1 - J_n`. -/
theorem D_step (h : IsStep x y F n) :
    D y (n+1) = D x n + ((n:ℝ) + 1) - J x F n := by
  have hs : ∑ i ∈ range (n+1+1), y i = ∑ i ∈ range (n+1), y i := by
    simp [sum_range_succ, h.endpoint]
  have hc : ∑ i ∈ range (n+1), y i
      = ∑ i ∈ range (n+1), x i - ((n:ℝ) + 1) + 2 * ∑ i ∈ range (n+1), flipA x F i := by
    rw [sum_congr rfl (step_point h.flip)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_one_range] <;> ring
  unfold D J
  rw [hs, hc]
  ring

/-- Second moment identity: `S_{n+1} - S_n = 2 D_n + n + 1`. -/
theorem S_step (h : IsStep x y F n) :
    S y (n+1) - S x n = 2 * D x n + ((n:ℝ) + 1) := by
  have hp : ∀ i ∈ range (n+1), y i ^ 2 = x i ^ 2 - 2 * x i + 1 := by
    intro i hi
    rw [step_point h.flip i hi]
    unfold flipA
    split_ifs <;> ring
  have hs : ∑ i ∈ range (n+1+1), y i ^ 2 = ∑ i ∈ range (n+1), y i ^ 2 := by
    simp [sum_range_succ, h.endpoint]
  have hc : ∑ i ∈ range (n+1), y i ^ 2
      = ∑ i ∈ range (n+1), x i ^ 2 - 2 * ∑ i ∈ range (n+1), x i + ((n:ℝ) + 1) := by
    rw [sum_congr rfl hp]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_one_range] <;> ring
  unfold S D
  rw [hs, hc]
  ring

/-- Third moment identity: `T_{n+1} - T_n = -3 S_n - 3 D_n - (n+1) + 2 V_n`. -/
theorem T_step (h : IsStep x y F n) :
    T y (n+1) - T x n = -3 * S x n - 3 * D x n - ((n:ℝ) + 1) + 2 * V x F n := by
  have hp : ∀ i ∈ range (n+1),
      y i ^ 3 = x i ^ 3 - 3 * x i ^ 2 + 3 * x i - 1 + 2 * flipA x F i ^ 3 := by
    intro i hi
    rw [step_point h.flip i hi]
    unfold flipA
    split_ifs <;> ring
  have hs : ∑ i ∈ range (n+1+1), y i ^ 3 = ∑ i ∈ range (n+1), y i ^ 3 := by
    simp [sum_range_succ, h.endpoint]
  have hc : ∑ i ∈ range (n+1), y i ^ 3
      = ∑ i ∈ range (n+1), x i ^ 3 - 3 * ∑ i ∈ range (n+1), x i ^ 2
        + 3 * ∑ i ∈ range (n+1), x i - ((n:ℝ) + 1)
        + 2 * ∑ i ∈ range (n+1), flipA x F i ^ 3 := by
    rw [sum_congr rfl hp]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_one_range] <;> ring
  unfold T S D V
  rw [hs, hc]
  ring

/-- `J_n^2 = (D_n + n + 1)^2 - D_{n+1}^2 - 2 D_{n+1} J_n`. -/
theorem J_sq (h : IsStep x y F n) :
    J x F n ^ 2 = (D x n + ((n:ℝ) + 1)) ^ 2 - D y (n+1) ^ 2 - 2 * D y (n+1) * J x F n := by
  rw [D_step h]
  ring

/-- Exact one-step identity: `ΔB = -7 S_n + n + 1 - 2 D_{n+1} J_n + 4 V_n - J_n^2`. -/
theorem B_step (h : IsStep x y F n) :
    B y (n+1) - B x n
      = -7 * S x n + ((n:ℝ) + 1) - 2 * D y (n+1) * J x F n + 4 * V x F n - J x F n ^ 2 := by
  have hS := S_step h
  have hT := T_step h
  have hS' : S y (n+1) = S x n + 2 * D x n + ((n:ℝ) + 1) := by linarith
  have hT' : T y (n+1) = T x n - 3 * S x n - 3 * D x n - ((n:ℝ) + 1) + 2 * V x F n := by
    linarith
  unfold B
  rw [D_step h, hS', hT']
  push_cast
  ring

/-- Scope: one-step inequality (6), assuming the estimate (4) `4V ≤ J²` as a hypothesis
(estimate (4) uses the integer path structure and is not formalized here). -/
theorem B_step_le (h : IsStep x y F n) (h4 : 4 * V x F n ≤ J x F n ^ 2) :
    B y (n+1) - B x n ≤ -7 * S x n + ((n:ℝ) + 1) - 2 * D y (n+1) * J x F n := by
  have := B_step h
  linarith

/-- Scope: summed bound. For a sequence of lists `X k` (order `k`) with flip sets `Fs k`,
each step valid, estimate (4) assumed at each step, `-D_{k+1} ≤ R` and `J_k ≥ 0`
(for `k < n`), with `R` of arbitrary sign:
`B_n ≤ B_0 - 7 ∑_{i<n} S_i + n(n+1)/2 + 2 R ∑_{i<n} J_i`. -/
theorem B_sum_bound (X : ℕ → ℕ → ℝ) (Fs : ℕ → Finset ℕ) (R : ℝ) :
    ∀ n : ℕ, (∀ k < n, IsStep (X k) (X (k+1)) (Fs k) k) →
    (∀ k < n, 4 * V (X k) (Fs k) k ≤ J (X k) (Fs k) k ^ 2) →
    (∀ k < n, -D (X (k+1)) (k+1) ≤ R) →
    (∀ k < n, 0 ≤ J (X k) (Fs k) k) →
    B (X n) n ≤ B (X 0) 0 - 7 * ∑ i ∈ range n, S (X i) i + (n:ℝ) * ((n:ℝ) + 1) / 2
      + 2 * R * ∑ i ∈ range n, J (X i) (Fs i) i := by
  intro n
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro hs h4 hR hJ
    have ih' := ih (fun k hk => hs k (by omega)) (fun k hk => h4 k (by omega))
      (fun k hk => hR k (by omega)) (fun k hk => hJ k (by omega))
    have hstep := B_step_le (hs n (by omega)) (h4 n (by omega))
    have hp : (-D (X (n+1)) (n+1)) * J (X n) (Fs n) n ≤ R * J (X n) (Fs n) n :=
      mul_le_mul_of_nonneg_right (hR n (by omega)) (hJ n (by omega))
    rw [sum_range_succ, sum_range_succ]
    push_cast
    linarith

end SuffixMoments

#print axioms SuffixMoments.D_step
#print axioms SuffixMoments.S_step
#print axioms SuffixMoments.T_step
#print axioms SuffixMoments.J_sq
#print axioms SuffixMoments.B_step
#print axioms SuffixMoments.B_step_le
#print axioms SuffixMoments.B_sum_bound
