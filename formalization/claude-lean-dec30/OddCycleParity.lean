import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# OddCycleParity

Parity argument from "Parity and the first boundary" (OddCycles.tex).

Indexing convention (made explicit here):
* the odd cycle has vertices `0, 1, …, 2n`;
* the path edges are `{k, k+1}` for `k < 2n`, with weight `β k` and quantity `L k`;
* the distinguished boundary edge is `{0, 2n}` (so `i = 0`, `j = 2n` in the paper),
  with weight `βb` and quantity `Lb`.

Abstracted inputs, taken as hypotheses (they are geometric facts in the paper):
* `(base)` on each path edge: `c_k + c_{k+1} - 2 + |x_k + x_{k+1}| ≤ L_k`;
* `(touch)` on the boundary edge: `c_0 + c_{2n} - x_0 + x_{2n} ≤ L_b`
  (this is the boundary value `F_ij = c_i + c_j - x_i + x_j`).

Constants, written out explicitly:
* `2Y = Σ_k β_k (c_k + c_{k+1}) + βb (c_0 + c_{2n})`;
* `B = Σ_k β_k + βb`;
* `Q = Y - B + b`, with `b = b_*` the minimum weight.

No global gain is assumed.
-/

namespace OddCycleParity

open Finset

/-- Alternating sum identity: `Σ_{k<m} (-1)^k (x_k + x_{k+1}) = x_0 - (-1)^m x_m`. -/
theorem alt_sum (x : ℕ → ℝ) :
    ∀ m : ℕ, ∑ k ∈ range m, (-1 : ℝ) ^ k * (x k + x (k + 1)) = x 0 - (-1 : ℝ) ^ m * x m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, alt_sum x m, pow_succ]
    ring

/-- On an even path the alternating sum is `x_0 - x_{2n}`. -/
theorem alt_sum_even (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (2 * n), (-1 : ℝ) ^ k * (x k + x (k + 1)) = x 0 - x (2 * n) := by
  rw [alt_sum x (2 * n), pow_mul]
  norm_num

/-- Path inequality by induction: `Σ_{i<2n} |x_i + x_{i+1}| ≥ |x_0 - x_{2n}|`. -/
theorem path_abs (x : ℕ → ℝ) :
    ∀ n : ℕ, |x 0 - x (2 * n)| ≤ ∑ i ∈ range (2 * n), |x i + x (i + 1)|
  | 0 => by simp
  | n + 1 => by
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
    have ih := path_abs x n
    rw [abs_le]
    constructor
    · linarith [le_abs_self (x 0 - x (2 * n)), neg_abs_le (x 0 - x (2 * n)),
        le_abs_self (x (2 * n) + x (2 * n + 1)), neg_abs_le (x (2 * n) + x (2 * n + 1)),
        le_abs_self (x (2 * n + 1) + x (2 * n + 1 + 1)),
        neg_abs_le (x (2 * n + 1) + x (2 * n + 1 + 1))]
    · linarith [le_abs_self (x 0 - x (2 * n)), neg_abs_le (x 0 - x (2 * n)),
        le_abs_self (x (2 * n) + x (2 * n + 1)), neg_abs_le (x (2 * n) + x (2 * n + 1)),
        le_abs_self (x (2 * n + 1) + x (2 * n + 1 + 1)),
        neg_abs_le (x (2 * n + 1) + x (2 * n + 1 + 1))]

/-- Weighted parity bound: if all path weights are at least `b ≥ 0`, then
`Σ β_k |x_k + x_{k+1}| ≥ b |x_0 - x_{2n}|`. -/
theorem weighted_path (x β : ℕ → ℝ) (n : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hβ : ∀ k, k < 2 * n → b ≤ β k) :
    b * |x 0 - x (2 * n)| ≤ ∑ k ∈ range (2 * n), β k * |x k + x (k + 1)| := by
  calc b * |x 0 - x (2 * n)|
      ≤ b * ∑ i ∈ range (2 * n), |x i + x (i + 1)| :=
        mul_le_mul_of_nonneg_left (path_abs x n) hb
    _ = ∑ i ∈ range (2 * n), b * |x i + x (i + 1)| := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ range (2 * n), β k * |x k + x (k + 1)| :=
        Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_right (hβ i (Finset.mem_range.mp hi)) (abs_nonneg _))

/-- Twice `Y`: `Σ_k β_k (c_k + c_{k+1}) + βb (c_0 + c_{2n})`, halved. -/
noncomputable def cycY (n : ℕ) (β : ℕ → ℝ) (βb : ℝ) (c : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range (2 * n), β k * (c k + c (k + 1)) + βb * (c 0 + c (2 * n))) / 2

/-- Total weight `B`. -/
noncomputable def cycB (n : ℕ) (β : ℕ → ℝ) (βb : ℝ) : ℝ :=
  ∑ k ∈ range (2 * n), β k + βb

/-- `Q = Y - B + b`. -/
noncomputable def cycQ (n : ℕ) (β : ℕ → ℝ) (βb : ℝ) (c : ℕ → ℝ) (b : ℝ) : ℝ :=
  cycY n β βb c - cycB n β βb + b

/-- Scope: the gain inequality (eq. `gain`) for an odd cycle of length `2n+1`, for all `n`
and minimum weight `b ≥ 0`. It is derived from `(touch)` on the boundary edge `{0,2n}` and
`(base)` on all path edges. With `x_0 ≤ 1` and `-1 ≤ x_{2n}` we get both
`Σ β L ≥ 2Y - 2B + βb(2 - x_0 + x_{2n}) + b(x_0 - x_{2n})` and `Σ β L ≥ 2Q`. -/
theorem gain (n : ℕ) (x c L β : ℕ → ℝ) (βb Lb b : ℝ)
    (hb : 0 ≤ b) (hβ : ∀ k, k < 2 * n → b ≤ β k) (hβb : b ≤ βb)
    (hx0 : x 0 ≤ 1) (hx1 : -1 ≤ x (2 * n))
    (hbase : ∀ k, k < 2 * n → c k + c (k + 1) - 2 + |x k + x (k + 1)| ≤ L k)
    (htouch : c 0 + c (2 * n) - x 0 + x (2 * n) ≤ Lb) :
    2 * cycY n β βb c - 2 * cycB n β βb + βb * (2 - x 0 + x (2 * n))
        + b * (x 0 - x (2 * n))
      ≤ ∑ k ∈ range (2 * n), β k * L k + βb * Lb
    ∧ 2 * cycQ n β βb c b ≤ ∑ k ∈ range (2 * n), β k * L k + βb * Lb := by
  have h1 : ∑ k ∈ range (2 * n), β k * (c k + c (k + 1) - 2 + |x k + x (k + 1)|)
      ≤ ∑ k ∈ range (2 * n), β k * L k :=
    Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (hbase k (Finset.mem_range.mp hk))
        (le_trans hb (hβ k (Finset.mem_range.mp hk))))
  have h2 : ∑ k ∈ range (2 * n), β k * (c k + c (k + 1) - 2 + |x k + x (k + 1)|)
      = ∑ k ∈ range (2 * n), β k * (c k + c (k + 1)) - 2 * ∑ k ∈ range (2 * n), β k
        + ∑ k ∈ range (2 * n), β k * |x k + x (k + 1)| := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hβb0 : 0 ≤ βb := le_trans hb hβb
  have h3 : βb * (c 0 + c (2 * n) - x 0 + x (2 * n)) ≤ βb * Lb :=
    mul_le_mul_of_nonneg_left htouch hβb0
  have h3' : βb * (c 0 + c (2 * n) - x 0 + x (2 * n))
      = βb * (c 0 + c (2 * n)) - 2 * βb + βb * (2 - x 0 + x (2 * n)) := by ring
  have h4 := weighted_path x β n b hb hβ
  have h5 : b * (x 0 - x (2 * n)) ≤ b * |x 0 - x (2 * n)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hb
  have hg : 2 * cycY n β βb c - 2 * cycB n β βb + βb * (2 - x 0 + x (2 * n))
        + b * (x 0 - x (2 * n))
      ≤ ∑ k ∈ range (2 * n), β k * L k + βb * Lb := by
    simp only [cycY, cycB]
    linarith
  refine ⟨hg, ?_⟩
  have hk : 0 ≤ (βb - b) * (2 - (x 0 - x (2 * n))) :=
    mul_nonneg (by linarith) (by linarith)
  have hk' : (βb - b) * (2 - (x 0 - x (2 * n)))
      = βb * (2 - x 0 + x (2 * n)) + b * (x 0 - x (2 * n)) - 2 * b := by ring
  have hQ : 2 * cycQ n β βb c b = 2 * cycY n β βb c - 2 * cycB n β βb + 2 * b := by
    simp only [cycQ]
    ring
  linarith

end OddCycleParity

-- Scope: alternating-sum identity on an even path.
#print axioms OddCycleParity.alt_sum_even
-- Scope: Σ_{i<2n} |x_i + x_{i+1}| ≥ |x_0 - x_{2n}| by induction.
#print axioms OddCycleParity.path_abs
-- Scope: weighted parity bound with minimum weight b.
#print axioms OddCycleParity.weighted_path
-- Scope: gain inequality and comparison with 2Q from (touch) and (base) only.
#print axioms OddCycleParity.gain
