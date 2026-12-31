import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MQEnergy

open Finset

/-- Elementary inequality `x e^{-x} ≤ 1 - e^{-x}` (from `x + 1 ≤ e^x`). -/
theorem mul_exp_neg_le (t : ℝ) : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
  have h1 := Real.add_one_le_exp t
  have h2 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-t) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_right h1 h3.le
  nlinarith [h4, h2]

/-- Symmetric square argument: under detailed balance,
`∑ π_i b_ij g_i g_j ≤ ∑ π_i b_ij g_i^2`. -/
theorem sym_square {ι : Type*} [Fintype ι] (π g : ι → ℝ) (b : ι → ι → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hb : ∀ i j, 0 ≤ b i j)
    (hdb : ∀ i j, π i * b i j = π j * b j i) :
    ∑ i, ∑ j, π i * b i j * g i * g j ≤ ∑ i, ∑ j, π i * b i j * g i ^ 2 := by
  have hsym : ∑ i, ∑ j, π i * b i j * g j ^ 2 = ∑ i, ∑ j, π i * b i j * g i ^ 2 := by
    calc ∑ i, ∑ j, π i * b i j * g j ^ 2
        = ∑ i, ∑ j, π j * b j i * g j ^ 2 :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hdb i j]))
      _ = ∑ j, ∑ i, π j * b j i * g j ^ 2 := Finset.sum_comm
      _ = ∑ i, ∑ j, π i * b i j * g i ^ 2 := rfl
  have h2 : 2 * ∑ i, ∑ j, π i * b i j * g i * g j
      ≤ ∑ i, ∑ j, π i * b i j * g i ^ 2 + ∑ i, ∑ j, π i * b i j * g j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    nlinarith [mul_nonneg (mul_nonneg (hπ i) (hb i j)) (sq_nonneg (g i - g j))]
  linarith

/-- Main theorem (scope: the finite unnormalized energy estimate for the changed
rates in quantile.tex, with sums over all pairs `i, j` (diagonal terms allowed,
they are harmless). Hypotheses: `π, b ≥ 0`, detailed balance, `g, v > 0`,
symmetric costs `x ≥ 0`, `w = exp(-x)`, and the resolvent equation
`(1 + ∑_j b_ij) g_i - ∑_j b_ij w_ij g_j = v_i`. -/
theorem energy_estimate {ι : Type*} [Fintype ι] (π g v : ι → ℝ) (b x : ι → ι → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hb : ∀ i j, 0 ≤ b i j)
    (hdb : ∀ i j, π i * b i j = π j * b j i)
    (hg : ∀ i, 0 < g i) (_hv : ∀ i, 0 < v i)
    (_hx : ∀ i j, 0 ≤ x i j) (_hxs : ∀ i j, x i j = x j i)
    (heq : ∀ i, (1 + ∑ j, b i j) * g i - ∑ j, b i j * Real.exp (-x i j) * g j = v i) :
    ∑ i, ∑ j, π i * b i j * Real.exp (-x i j) * g i * g j * x i j
      ≤ ∑ i, π i * g i * v i := by
  -- Step A: use x e^{-x} ≤ 1 - e^{-x}
  have hA : ∑ i, ∑ j, π i * b i j * Real.exp (-x i j) * g i * g j * x i j
      ≤ ∑ i, ∑ j, (π i * b i j * g i * g j
          - π i * b i j * Real.exp (-x i j) * g i * g j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hc : 0 ≤ π i * b i j * g i * g j :=
      mul_nonneg (mul_nonneg (mul_nonneg (hπ i) (hb i j)) (hg i).le) (hg j).le
    calc π i * b i j * Real.exp (-x i j) * g i * g j * x i j
        = (π i * b i j * g i * g j) * (x i j * Real.exp (-x i j)) := by ring
      _ ≤ (π i * b i j * g i * g j) * (1 - Real.exp (-x i j)) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_le _) hc
      _ = π i * b i j * g i * g j - π i * b i j * Real.exp (-x i j) * g i * g j := by ring
  simp only [Finset.sum_sub_distrib] at hA
  -- Step B: symmetric square argument
  have hB := sym_square π g b hπ hb hdb
  -- Step C: resolvent multiplication
  have hrow : ∀ i, π i * g i * v i = π i * g i ^ 2 + ∑ j, π i * b i j * g i ^ 2
      - ∑ j, π i * b i j * Real.exp (-x i j) * g i * g j := by
    intro i
    rw [← heq i]
    rw [show ∑ j, π i * b i j * g i ^ 2 = (π i * g i ^ 2) * ∑ j, b i j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)]
    rw [show ∑ j, π i * b i j * Real.exp (-x i j) * g i * g j
        = (π i * g i) * ∑ j, b i j * Real.exp (-x i j) * g j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)]
    ring
  have hR : ∑ i, π i * g i * v i = ∑ i, π i * g i ^ 2 + ∑ i, ∑ j, π i * b i j * g i ^ 2
      - ∑ i, ∑ j, π i * b i j * Real.exp (-x i j) * g i * g j := by
    rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have hG : 0 ≤ ∑ i, π i * g i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hπ i) (sq_nonneg _))
  linarith

end MQEnergy

#print axioms MQEnergy.mul_exp_neg_le
#print axioms MQEnergy.sym_square
#print axioms MQEnergy.energy_estimate
