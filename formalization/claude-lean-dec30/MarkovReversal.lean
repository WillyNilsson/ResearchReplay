import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MarkovReversal

Setting: states of an arbitrary type `α`. We have masses `m i ≠ 0`, holding rates
`lam i ≠ 0`, jump rates `q i j` with `m i * q i j = m j * q j i`, and the jump
chain `P0 a b = q a b / lam a`.

A path with `n` jumps is `f : ℕ → α` restricted to `0, …, n`. Its start is `f 0`,
its end is `f n`, and `n = 0` is allowed. The reversed path is
`fun a => f (n - a)`.
-/

namespace MarkovReversal

open Finset

variable {α : Type*}

/-- Jump chain `P⁰_{ab} = q_{ab} / λ_a`. -/
noncomputable def P0 (q : α → α → ℝ) (lam : α → ℝ) (a b : α) : ℝ := q a b / lam a

/-- Detailed balance of `P⁰` with respect to `m_i λ_i`. -/
theorem balance_P0 (m lam : α → ℝ) (q : α → α → ℝ)
    (hdb : ∀ i j, m i * q i j = m j * q j i) (hl : ∀ i, lam i ≠ 0) (i j : α) :
    m i * lam i * P0 q lam i j = m j * lam j * P0 q lam j i := by
  unfold P0
  have h1 : lam i * (q i j / lam i) = q i j := by
    have := hl i
    field_simp
  have h2 : lam j * (q j i / lam j) = q j i := by
    have := hl j
    field_simp
  rw [mul_assoc, h1, mul_assoc, h2]
  exact hdb i j

/-- Telescoped product: for every path with `n` jumps (including `n = 0`). -/
theorem telescope (m lam : α → ℝ) (q : α → α → ℝ)
    (hdb : ∀ i j, m i * q i j = m j * q j i) (hl : ∀ i, lam i ≠ 0) (f : ℕ → α) :
    ∀ n : ℕ, m (f 0) * lam (f 0) * ∏ a ∈ range n, P0 q lam (f a) (f (a + 1))
      = m (f n) * lam (f n) * ∏ a ∈ range n, P0 q lam (f (a + 1)) (f a)
  | 0 => by simp
  | n + 1 => by
    have ih := telescope m lam q hdb hl f n
    have hb := balance_P0 m lam q hdb hl (f n) (f (n + 1))
    rw [prod_range_succ, prod_range_succ]
    linear_combination (P0 q lam (f n) (f (n + 1))) * ih
      + (∏ a ∈ range n, P0 q lam (f (a + 1)) (f a)) * hb

/-- Suffix identity with endpoint killing `k`, for a suffix `f 0, …, f n` of any length. -/
theorem suffix_identity (m lam k : α → ℝ) (q : α → α → ℝ)
    (hdb : ∀ i j, m i * q i j = m j * q j i) (hm : ∀ i, m i ≠ 0) (hl : ∀ i, lam i ≠ 0)
    (f : ℕ → α) (n : ℕ) :
    (∏ a ∈ range n, P0 q lam (f a) (f (a + 1))) * (k (f n) / lam (f n))
      = m (f n) * k (f n) / (m (f 0) * lam (f 0))
          * ∏ a ∈ range n, P0 q lam (f (a + 1)) (f a) := by
  have T := telescope m lam q hdb hl f n
  have h0 : m (f 0) * lam (f 0) ≠ 0 := mul_ne_zero (hm _) (hl _)
  have hA : (∏ a ∈ range n, P0 q lam (f a) (f (a + 1)))
      = m (f n) * lam (f n) * (∏ a ∈ range n, P0 q lam (f (a + 1)) (f a))
          / (m (f 0) * lam (f 0)) := by
    rw [eq_div_iff h0]
    linear_combination T
  rw [hA, div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero h0 (hl _)) h0]
  ring

/-- Reversing the path reverses the order of the backward product. -/
theorem reverse_prod (q : α → α → ℝ) (lam : α → ℝ) (f : ℕ → α) (n : ℕ) :
    ∏ a ∈ range n, P0 q lam (f (n - a)) (f (n - (a + 1)))
      = ∏ a ∈ range n, P0 q lam (f (a + 1)) (f a) := by
  have h := Finset.prod_range_reflect (fun j => P0 q lam (f (j + 1)) (f j)) n
  refine Eq.trans ?_ h
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  have e1 : n - 1 - j + 1 = n - j := by omega
  have e2 : n - 1 - j = n - (j + 1) := by omega
  show P0 q lam (f (n - j)) (f (n - (j + 1)))
    = P0 q lam (f (n - 1 - j + 1)) (f (n - 1 - j))
  rw [e1, e2]

/-- Reversal invariance with initial masses `m_i λ_i` (any length, including 0). -/
theorem reversal_invariance (m lam : α → ℝ) (q : α → α → ℝ)
    (hdb : ∀ i j, m i * q i j = m j * q j i) (hl : ∀ i, lam i ≠ 0)
    (f : ℕ → α) (n : ℕ) :
    m (f 0) * lam (f 0) * ∏ a ∈ range n, P0 q lam (f a) (f (a + 1))
      = m ((fun a => f (n - a)) 0) * lam ((fun a => f (n - a)) 0)
          * ∏ a ∈ range n, P0 q lam ((fun a => f (n - a)) a) ((fun a => f (n - a)) (a + 1)) := by
  show _ = m (f (n - 0)) * lam (f (n - 0))
      * ∏ a ∈ range n, P0 q lam (f (n - a)) (f (n - (a + 1)))
  rw [Nat.sub_zero, reverse_prod]
  exact telescope m lam q hdb hl f n

/- Scope: the main statement. For a path `f 0, …, f n` of arbitrary length `n`
(including `n = 0`) in an arbitrary type, the killed mass
`m_{i_0} h_{i_0} ∏ P⁰_{i_{a-1} i_a} · h_{i_n}/λ_{i_n}` equals the same expression
for the reversed path `a ↦ f (n - a)`. This uses only `m_i q_ij = m_j q_ji`,
`m_i ≠ 0` and `λ_i ≠ 0`. -/
theorem killed_reversal_invariance (m lam h : α → ℝ) (q : α → α → ℝ)
    (hdb : ∀ i j, m i * q i j = m j * q j i) (hl : ∀ i, lam i ≠ 0)
    (f : ℕ → α) (n : ℕ) :
    m (f 0) * h (f 0) * (∏ a ∈ range n, P0 q lam (f a) (f (a + 1))) * (h (f n) / lam (f n))
      = m ((fun a => f (n - a)) 0) * h ((fun a => f (n - a)) 0)
          * (∏ a ∈ range n,
              P0 q lam ((fun a => f (n - a)) a) ((fun a => f (n - a)) (a + 1)))
          * (h ((fun a => f (n - a)) n) / lam ((fun a => f (n - a)) n)) := by
  show _ = m (f (n - 0)) * h (f (n - 0))
      * (∏ a ∈ range n, P0 q lam (f (n - a)) (f (n - (a + 1))))
      * (h (f (n - n)) / lam (f (n - n)))
  rw [Nat.sub_zero, Nat.sub_self, reverse_prod]
  have T := telescope m lam q hdb hl f n
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (hl _) (hl _)]
  linear_combination (h (f 0) * h (f n)) * T

end MarkovReversal

#print axioms MarkovReversal.balance_P0
#print axioms MarkovReversal.telescope
#print axioms MarkovReversal.suffix_identity
#print axioms MarkovReversal.reversal_invariance
#print axioms MarkovReversal.killed_reversal_invariance
