import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MarkovClockTail

Formalization of the deterministic inequality used in the "heavy jumps" estimate:
for an ordered list of nonnegative numbers `x 0, …, x (n-1)` and `1 < p ≤ 2`,
  `(∑ i, x i)^p ≤ ∑ i, x i^p + p * ∑_{i<j} x i^(p-1) * x j`.

All analytic ingredients (convexity of `exp`, weighted AM–GM, the tangent
inequality and subadditivity at exponent `p-1 ∈ (0,1]`) are proved here from
`Real.add_one_le_exp`; no extra hypotheses are assumed.

Stochastic steps NOT formalized (left open): the bound `(heavy)` itself, i.e. the
use of the clock estimate `(clock)` for the conditional expected sum of later
large-jump ray norms on `C_K`, the geometric summation over `K < w(g_e)/h^p`,
the use of `(mass)`, and the final Hölder step. Only the ordered-list
inequality is proved.
-/

namespace MarkovClockTail

open Finset

/-- Convexity of `exp` (two points), from `x + 1 ≤ exp x`. -/
lemma exp_convex (q a b : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.exp (q * a + (1 - q) * b) ≤ q * Real.exp a + (1 - q) * Real.exp b := by
  have hE : 0 < Real.exp (q * a + (1 - q) * b) := Real.exp_pos _
  have ha : Real.exp a = Real.exp (q * a + (1 - q) * b) *
      Real.exp (a - (q * a + (1 - q) * b)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hb : Real.exp b = Real.exp (q * a + (1 - q) * b) *
      Real.exp (b - (q * a + (1 - q) * b)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : q * Real.exp (q * a + (1 - q) * b) * ((a - (q * a + (1 - q) * b)) + 1)
      ≤ q * Real.exp (q * a + (1 - q) * b) * Real.exp (a - (q * a + (1 - q) * b)) :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg hq0 hE.le)
  have h2 : (1 - q) * Real.exp (q * a + (1 - q) * b) * ((b - (q * a + (1 - q) * b)) + 1)
      ≤ (1 - q) * Real.exp (q * a + (1 - q) * b) * Real.exp (b - (q * a + (1 - q) * b)) :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg (by linarith) hE.le)
  calc Real.exp (q * a + (1 - q) * b)
      = q * Real.exp (q * a + (1 - q) * b) * ((a - (q * a + (1 - q) * b)) + 1)
        + (1 - q) * Real.exp (q * a + (1 - q) * b) * ((b - (q * a + (1 - q) * b)) + 1) := by
        ring
    _ ≤ q * Real.exp (q * a + (1 - q) * b) * Real.exp (a - (q * a + (1 - q) * b))
        + (1 - q) * Real.exp (q * a + (1 - q) * b) * Real.exp (b - (q * a + (1 - q) * b)) :=
        add_le_add h1 h2
    _ = q * Real.exp a + (1 - q) * Real.exp b := by rw [ha, hb]; ring

/-- Weighted AM–GM for two positive reals. -/
lemma amgm {u v q : ℝ} (hu : 0 < u) (hv : 0 < v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    u ^ q * v ^ (1 - q) ≤ q * u + (1 - q) * v := by
  rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv, ← Real.exp_add]
  have key := exp_convex q (Real.log u) (Real.log v) hq0 hq1
  rw [Real.exp_log hu, Real.exp_log hv] at key
  have e : Real.log u * q + Real.log v * (1 - q) = q * Real.log u + (1 - q) * Real.log v := by
    ring
  rw [e]; exact key

/-- Tangent inequality for exponent `q ∈ [0,1]`, multiplied by `S`. -/
lemma tangent {q S y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hS : 0 ≤ S) (hy : 0 ≤ y) :
    S * (S + y) ^ q ≤ S * S ^ q + q * S ^ q * y := by
  rcases hS.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul, zero_add]
    exact mul_nonneg (mul_nonneg hq0 (Real.rpow_nonneg le_rfl _)) hy
  · have hu : 0 < S + y := by linarith
    have am := amgm hu h hq0 hq1
    have hSq : 0 ≤ S ^ q := Real.rpow_nonneg h.le _
    have m := mul_le_mul_of_nonneg_right am hSq
    have e : S ^ (1 - q) * S ^ q = S := by
      rw [← Real.rpow_add h]
      have : 1 - q + q = 1 := by ring
      rw [this, Real.rpow_one]
    calc S * (S + y) ^ q = (S + y) ^ q * S ^ (1 - q) * S ^ q := by rw [mul_assoc, e]; ring
      _ ≤ (q * (S + y) + (1 - q) * S) * S ^ q := m
      _ = S * S ^ q + q * S ^ q * y := by ring

lemma le_aux {a s q : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    a ≤ a ^ q * s ^ (1 - q) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg (by linarith) _)
  · calc a = a ^ q * a ^ (1 - q) := by
          rw [← Real.rpow_add h]
          have : q + (1 - q) = 1 := by ring
          rw [this, Real.rpow_one]
      _ ≤ a ^ q * s ^ (1 - q) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le has (by linarith))
            (Real.rpow_nonneg h.le _)

/-- Subadditivity of `t ↦ t^q` for `0 < q ≤ 1`. -/
lemma subadd {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (a + b) ^ q ≤ a ^ q + b ^ q := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, Real.zero_rpow hq0.ne']
    norm_num
  · have h1 : a ≤ a ^ q * (a + b) ^ (1 - q) := le_aux ha (by linarith) hq0.le hq1
    have h2 : b ≤ b ^ q * (a + b) ^ (1 - q) := le_aux hb (by linarith) hq0.le hq1
    have hs : (a + b) ^ q * (a + b) ^ (1 - q) = a + b := by
      rw [← Real.rpow_add h]
      have : q + (1 - q) = 1 := by ring
      rw [this, Real.rpow_one]
    have hpos : 0 < (a + b) ^ (1 - q) := Real.rpow_pos_of_pos h _
    refine le_of_mul_le_mul_right ?_ hpos
    calc (a + b) ^ q * (a + b) ^ (1 - q) = a + b := hs
      _ ≤ a ^ q * (a + b) ^ (1 - q) + b ^ q * (a + b) ^ (1 - q) := add_le_add h1 h2
      _ = (a ^ q + b ^ q) * (a + b) ^ (1 - q) := by ring

/-- Finite subadditivity at exponent `q ∈ (0,1]`. -/
lemma finsub (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    (∑ i ∈ range n, x i) ^ q ≤ ∑ i ∈ range n, x i ^ q := by
  induction n with
  | zero => simp only [Finset.sum_range_zero, Real.zero_rpow hq0.ne', le_refl]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    calc (∑ i ∈ range n, x i + x n) ^ q ≤ (∑ i ∈ range n, x i) ^ q + x n ^ q :=
          subadd (Finset.sum_nonneg (fun i _ => hx i)) (hx n) hq0 hq1
      _ ≤ ∑ i ∈ range n, x i ^ q + x n ^ q := by linarith

lemma rpow_split {z p : ℝ} (hz : 0 ≤ z) (hp : 1 ≤ p) : z ^ p = z * z ^ (p - 1) := by
  have h : p = 1 + (p - 1) := by ring
  conv_lhs => rw [h]
  rw [Real.rpow_add' hz (ne_of_gt (by linarith)), Real.rpow_one]

/-- Two-term case: `(S+y)^p ≤ S^p + y^p + p S^(p-1) y` for `1 < p ≤ 2`. -/
lemma two_term {p S y : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hS : 0 ≤ S) (hy : 0 ≤ y) :
    (S + y) ^ p ≤ S ^ p + y ^ p + p * S ^ (p - 1) * y := by
  rw [rpow_split (add_nonneg hS hy) hp1.le, rpow_split hS hp1.le, rpow_split hy hp1.le]
  have h1 : S * (S + y) ^ (p - 1) ≤ S * S ^ (p - 1) + (p - 1) * S ^ (p - 1) * y :=
    tangent (by linarith) (by linarith) hS hy
  have h2 : (S + y) ^ (p - 1) ≤ S ^ (p - 1) + y ^ (p - 1) :=
    subadd hS hy (by linarith) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hy
  calc (S + y) * (S + y) ^ (p - 1) = S * (S + y) ^ (p - 1) + y * (S + y) ^ (p - 1) := by ring
    _ ≤ (S * S ^ (p - 1) + (p - 1) * S ^ (p - 1) * y) + y * (S ^ (p - 1) + y ^ (p - 1)) :=
        add_le_add h1 h3
    _ = S * S ^ (p - 1) + y * y ^ (p - 1) + p * S ^ (p - 1) * y := by ring

-- Scope: the deterministic ordered-list inequality from the excerpt, for every
-- finite list x 0, …, x (n-1) of nonnegative reals and every 1 < p ≤ 2:
-- (∑ x_i)^p ≤ ∑ x_i^p + p ∑_{i<j} x_i^(p-1) x_j. Stochastic parts of (heavy) are not covered.
theorem ordered_pow_sum_le (p : ℝ) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    (∑ i ∈ range n, x i) ^ p ≤ ∑ i ∈ range n, x i ^ p
      + p * ∑ j ∈ range n, ∑ i ∈ range j, x i ^ (p - 1) * x j := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero, mul_zero, add_zero,
      Real.zero_rpow (ne_of_gt (by linarith : (0:ℝ) < p)), le_refl]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have hS : 0 ≤ ∑ i ∈ range n, x i := Finset.sum_nonneg (fun i _ => hx i)
    have two := two_term hp1 hp2 hS (hx n)
    have sub := finsub (p - 1) (by linarith) (by linarith) x hx n
    have hT : ∑ i ∈ range n, x i ^ (p - 1) * x n = (∑ i ∈ range n, x i ^ (p - 1)) * x n := by
      rw [Finset.sum_mul]
    have m := mul_le_mul_of_nonneg_left sub (mul_nonneg (by linarith : (0:ℝ) ≤ p) (hx n))
    have m' : p * (∑ i ∈ range n, x i) ^ (p - 1) * x n
        ≤ p * ((∑ i ∈ range n, x i ^ (p - 1)) * x n) := by
      calc p * (∑ i ∈ range n, x i) ^ (p - 1) * x n
          = p * x n * (∑ i ∈ range n, x i) ^ (p - 1) := by ring
        _ ≤ p * x n * ∑ i ∈ range n, x i ^ (p - 1) := m
        _ = p * ((∑ i ∈ range n, x i ^ (p - 1)) * x n) := by ring
    rw [hT, mul_add]
    linarith [ih, two, m']

end MarkovClockTail

#print axioms MarkovClockTail.ordered_pow_sum_le
