import Cube.Enumerate

/-! Uniform small-rank estimate after normalization to subsets. -/

namespace Cube.Table

open Finset
open scoped Classical

noncomputable section

theorem factorial_ratio {j n : ℕ} (hj : j < n) :
    (2^j)^n ≤ 4^n * (j.factorial * (2^(n-1)).choose j) := by
  let N := 2^(n-1)
  have he : 2^n ≤ 4 * (N + 1 - j) := by
    unfold N
    match n with
    | 0 => omega
    | 1 => simp at hj; simp [hj]
    | k + 2 =>
      rw [show k + 2 - 1 = k+1 by omega, pow_succ 2 (k+1), pow_succ 2 k]
      have h := Nat.lt_two_pow_self (n := k)
      omega
  calc
    _ = (2^n)^j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (4 * (N + 1 - j))^j := Nat.pow_le_pow_left he _
    _ = 4^j * (N + 1 - j)^j := by rw [mul_pow]
    _ ≤ 4^n * N.descFactorial j := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj.le)
      (Nat.pow_sub_le_descFactorial N j)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]

theorem trap_bound {j n : ℕ} (hj : j < n) (m t : ℕ) :
    trapCount j m t ≤ 2^n * (2*n)^(2*m*t) := by
  let X := (2*n)^(2*m*t)
  have hn : 0 < n := Nat.zero_lt_of_lt hj
  have hx : 0 < X := by unfold X; positivity
  calc
    _ ≤ 2^j + X := by
      unfold trapCount X
      rw [← mul_pow, pow_mul (2*n) (2*m) t]
      exact Nat.add_le_add_left (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (by omega) _) _) _
    _ ≤ 2^j * X + 2^j * X := Nat.add_le_add (Nat.le_mul_of_pos_right _ hx)
      (Nat.le_mul_of_pos_left _ (by positivity))
    _ = 2^(j+1) * X := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)

/-- An arbitrary small exponential base is available for the codimension
n-j. The cost is a fixed polynomial and the factor 16^n. -/
theorem sparse_bound {R : Type*} [Fintype R] [DecidableEq R]
    (o : R) {j m t : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hm : SmallChance ρ m)
    (hp : (3/4 : ℝ)^t ≤ ρ) (hj : j < Fintype.card R) :
    ((Family o (threshold m t) j).card : ℝ) ≤
      ((normals o).card.choose j : ℝ) *
      (16 ^ Fintype.card R * (2 * Fintype.card R : ℝ) ^ (2*m*t) *
        ρ ^ (Fintype.card R - j)) := by
  let n := Fintype.card R
  let N := (normals o).card
  let L := threshold m t
  have he := tables_bound (C := Fin j) (R := R) hρ hm hp (by simpa using hj)
  rw [Fintype.card_fin] at he
  have hs : ((Family o L j).card : ℝ) * (j.factorial : ℝ) ≤
      ((tables R (Fin j) L).card : ℝ) := by exact_mod_cast ordered_count o L j
  have h₁ : (trapCount j m t : ℝ) ≤ (2 : ℝ)^n * (2*n : ℝ)^(2*m*t) := by
    exact_mod_cast trap_bound hj m t
  have h₂ : ((2 : ℝ)^j)^n ≤ (4 : ℝ)^n * ((j.factorial : ℝ) * (N.choose j : ℝ)) := by
    unfold N
    rw [card_normals]
    exact_mod_cast factorial_ratio hj
  have heq : (16 : ℝ)^n = (2 : ℝ)^n * (2 : ℝ)^n * (4 : ℝ)^n := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j.factorial : ℝ))
  refine (hs.trans he).trans ?_
  calc
    _ ≤ (2 : ℝ)^n * (((2 : ℝ)^n * (2*n : ℝ)^(2*m*t)) * ρ^(n-j) *
        ((4 : ℝ)^n * ((j.factorial : ℝ) * (N.choose j : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂ (by positivity) (by positivity))
        (by positivity)
    _ = _ := by
      change _ = (N.choose j : ℝ) * ((16 : ℝ)^n * (2*n : ℝ)^(2*m*t) *
        ρ^(n-j)) * (j.factorial : ℝ)
      rw [heq]
      ring

end
end Cube.Table
