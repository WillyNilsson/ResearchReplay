import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQMask: the key incidence estimate (probability-vector step of the product lemma)

Rows are indexed by a finite type `ι`, columns by a finite type `κ`.
The mask `H` is a decidable relation.
Its hypothesis `hH` says that two distinct columns share at most one row.
The weights `p` (rows) and `q` (columns) are nonnegative.
They have totals `A = ∑ p` and `B = ∑ q`.
We assume `p i ≤ m` and `q j ≤ n`.

The main result is

  `(∑ᵢ ∑ⱼ 1_H(i,j) pᵢ qⱼ)² ≤ A * B * (m * B + n * A)`.

No hypothesis `0 ≤ m` or `0 ≤ n` is assumed.
Zero weights are allowed and no normalization is needed.
-/

namespace MQMask

open Finset

/-- Indicator of the mask `H`, as a real number. -/
def ind {ι κ : Type*} (H : ι → κ → Prop) [∀ i j, Decidable (H i j)]
    (i : ι) (j : κ) : ℝ :=
  if H i j then 1 else 0

lemma ind_mul_bounds {ι κ : Type*} (H : ι → κ → Prop) [∀ i j, Decidable (H i j)]
    (i : ι) (j j' : κ) :
    0 ≤ ind H i j * ind H i j' ∧ ind H i j * ind H i j' ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

/-- Weighted Cauchy–Schwarz: `(∑ pᵢ rᵢ)² ≤ (∑ pᵢ) (∑ pᵢ rᵢ²)` for `p ≥ 0`. -/
theorem weighted_cs {ι : Type*} [Fintype ι] (p r : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * r i) ^ 2 ≤ (∑ i, p i) * ∑ i, p i * r i ^ 2 := by
  have hc : (∑ i, Real.sqrt (p i) * (Real.sqrt (p i) * r i)) ^ 2
      ≤ (∑ i, Real.sqrt (p i) ^ 2) * ∑ i, (Real.sqrt (p i) * r i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h1 : ∑ i, Real.sqrt (p i) * (Real.sqrt (p i) * r i) = ∑ i, p i * r i :=
    Finset.sum_congr rfl (fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hp i)])
  have h2 : ∑ i, Real.sqrt (p i) ^ 2 = ∑ i, p i :=
    Finset.sum_congr rfl (fun i _ => by rw [Real.sq_sqrt (hp i)])
  have h3 : ∑ i, (Real.sqrt (p i) * r i) ^ 2 = ∑ i, p i * r i ^ 2 :=
    Finset.sum_congr rfl (fun i _ => by rw [mul_pow, Real.sq_sqrt (hp i)])
  rw [h1, h2, h3] at hc
  exact hc

/-- Off-diagonal collisions: for distinct columns at most one row is shared. -/
lemma offdiag_le {ι κ : Type*} [Fintype ι] (H : ι → κ → Prop) [∀ i j, Decidable (H i j)]
    (p : ι → ℝ) (m : ℝ) (hpm : ∀ i, p i ≤ m) (hm : 0 ≤ m)
    (hH : ∀ j j' : κ, j ≠ j' → ∀ i i' : ι, H i j → H i j' → H i' j → H i' j' → i = i')
    (j j' : κ) (hjj : j ≠ j') :
    ∑ i, p i * (ind H i j * ind H i j') ≤ m := by
  by_cases hex : ∃ i0, H i0 j ∧ H i0 j'
  · obtain ⟨i0, h1, h2⟩ := hex
    rw [Finset.sum_eq_single i0]
    · simp only [ind, if_pos h1, if_pos h2, mul_one]
      exact hpm i0
    · intro b _ hb
      have : ind H b j * ind H b j' = 0 := by
        unfold ind
        by_cases hb1 : H b j
        · by_cases hb2 : H b j'
          · exact absurd (hH j j' hjj b i0 hb1 hb2 h1 h2) hb
          · simp [hb2]
        · simp [hb1]
      rw [this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  · have hz : ∑ i, p i * (ind H i j * ind H i j') = 0 :=
      Finset.sum_eq_zero (fun i _ => by
        have : ind H i j * ind H i j' = 0 := by
          unfold ind
          by_cases hb1 : H i j
          · by_cases hb2 : H i j'
            · exact absurd ⟨i, hb1, hb2⟩ hex
            · simp [hb2]
          · simp [hb1]
        rw [this, mul_zero])
    rw [hz]
    exact hm

/-- Intermediate collision lemma.
`∑ᵢ pᵢ (∑ⱼ 1_H qⱼ)² ≤ n A B + m B²`.
Diagonal terms give at most `n A B`.
Off-diagonal terms give at most `m B²`.
This lemma assumes `0 ≤ m`. -/
theorem collision {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : ι → κ → Prop) [∀ i j, Decidable (H i j)]
    (p : ι → ℝ) (q : κ → ℝ) (m n : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hpm : ∀ i, p i ≤ m) (hqn : ∀ j, q j ≤ n) (hm : 0 ≤ m)
    (hH : ∀ j j' : κ, j ≠ j' → ∀ i i' : ι, H i j → H i j' → H i' j → H i' j' → i = i') :
    ∑ i, p i * (∑ j, ind H i j * q j) ^ 2
      ≤ n * (∑ i, p i) * (∑ j, q j) + m * (∑ j, q j) ^ 2 := by
  classical
  have hA : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => hp i)
  have expand : ∀ i, p i * (∑ j, ind H i j * q j) ^ 2
      = ∑ j, ∑ j', q j * q j' * (p i * (ind H i j * ind H i j')) := by
    intro i
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j' _ => by ring)
  have swap : ∑ i, ∑ j, ∑ j', q j * q j' * (p i * (ind H i j * ind H i j'))
      = ∑ j, ∑ j', q j * q j' * ∑ i, p i * (ind H i j * ind H i j') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    rw [Finset.mul_sum]
  have hT : ∀ j j', q j * q j' * ∑ i, p i * (ind H i j * ind H i j')
      ≤ (if j = j' then q j ^ 2 * (∑ i, p i) else 0) + q j * q j' * m := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      rw [if_pos rfl]
      have hS : ∑ i, p i * (ind H i j * ind H i j) ≤ ∑ i, p i :=
        Finset.sum_le_sum (fun i _ => by
          have h := (ind_mul_bounds H i j j).2
          have h' := (ind_mul_bounds H i j j).1
          have := hp i
          nlinarith)
      have h0 := mul_nonneg (hq j) (hq j)
      nlinarith [mul_le_mul_of_nonneg_left hS h0, mul_nonneg h0 hm]
    · rw [if_neg hjj, zero_add]
      exact mul_le_mul_of_nonneg_left (offdiag_le H p m hpm hm hH j j' hjj)
        (mul_nonneg (hq j) (hq j'))
  have hdiag : ∑ j, q j ^ 2 * (∑ i, p i) ≤ ∑ j, n * q j * (∑ i, p i) :=
    Finset.sum_le_sum (fun j _ => by
      have h1 := hq j
      have h2 := hqn j
      have h3 : q j ^ 2 ≤ n * q j := by nlinarith
      exact mul_le_mul_of_nonneg_right h3 hA)
  have hdiag' : ∑ j, n * q j * (∑ i, p i) = n * (∑ i, p i) * ∑ j, q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  calc ∑ i, p i * (∑ j, ind H i j * q j) ^ 2
        = ∑ j, ∑ j', q j * q j' * ∑ i, p i * (ind H i j * ind H i j') := by
          rw [Finset.sum_congr rfl (fun i _ => expand i), swap]
    _ ≤ ∑ j, ∑ j', ((if j = j' then q j ^ 2 * (∑ i, p i) else 0) + q j * q j' * m) :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun j' _ => hT j j'))
    _ = ∑ j, q j ^ 2 * (∑ i, p i) + m * (∑ j, q j) ^ 2 := by
          rw [sq (∑ j, q j), Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j' _ => by ring)
    _ ≤ n * (∑ i, p i) * (∑ j, q j) + m * (∑ j, q j) ^ 2 := by
          linarith

/-- Key incidence estimate (main theorem).
Take nonnegative row weights `p ≤ m` and column weights `q ≤ n`.
Their totals are `A = ∑ p` and `B = ∑ q`.
Suppose distinct columns of the mask share at most one row.
Then `(∑ᵢ ∑ⱼ 1_H pᵢ qⱼ)² ≤ A B (m B + n A)`.
No sign assumption on `m`, `n` is made.
No normalization of `p`, `q` is needed, so zero totals are allowed. -/
theorem key_incidence {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : ι → κ → Prop) [∀ i j, Decidable (H i j)]
    (p : ι → ℝ) (q : κ → ℝ) (m n : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hpm : ∀ i, p i ≤ m) (hqn : ∀ j, q j ≤ n)
    (hH : ∀ j j' : κ, j ≠ j' → ∀ i i' : ι, H i j → H i j' → H i' j → H i' j' → i = i') :
    (∑ i, ∑ j, ind H i j * p i * q j) ^ 2
      ≤ (∑ i, p i) * (∑ j, q j) * (m * (∑ j, q j) + n * (∑ i, p i)) := by
  by_cases hm : 0 ≤ m
  · have hA : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => hp i)
    have hS : ∑ i, ∑ j, ind H i j * p i * q j = ∑ i, p i * ∑ j, ind H i j * q j :=
      Finset.sum_congr rfl (fun i _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring))
    calc (∑ i, ∑ j, ind H i j * p i * q j) ^ 2
          = (∑ i, p i * ∑ j, ind H i j * q j) ^ 2 := by rw [hS]
      _ ≤ (∑ i, p i) * ∑ i, p i * (∑ j, ind H i j * q j) ^ 2 :=
            weighted_cs p _ hp
      _ ≤ (∑ i, p i) * (n * (∑ i, p i) * (∑ j, q j) + m * (∑ j, q j) ^ 2) :=
            mul_le_mul_of_nonneg_left (collision H p q m n hp hq hpm hqn hm hH) hA
      _ = (∑ i, p i) * (∑ j, q j) * (m * (∑ j, q j) + n * (∑ i, p i)) := by ring
  · have : IsEmpty ι := ⟨fun i => by linarith [hp i, hpm i]⟩
    simp

end MQMask

#print axioms MQMask.collision
#print axioms MQMask.key_incidence
