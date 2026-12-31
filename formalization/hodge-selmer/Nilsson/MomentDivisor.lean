module

public import Nilsson.MomentWeights
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Explicit subpower divisor bound

For every ε > 0, the divisor count is at most C(ε) n^ε.
This pays both for q' choices and for the nonzero diagonal product
in the integral cusp estimate.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

def divisorRatio (ε : ℝ) := (2 : ℝ)^(-ε)

def divisorCut (ε : ℝ) := ⌊(2 : ℝ)^(1/ε)⌋₊

def divisorConstant (ε : ℝ) :=
  ((1-divisorRatio ε)⁻¹)^(divisorCut ε + 1)

variable {ε : ℝ}

theorem divisorRatio_lt (hε : 0 < ε) : divisorRatio ε < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem divisorConstant_pos (hε : 0 < ε) : 0 < divisorConstant ε := by
  have h := sub_pos.mpr (divisorRatio_lt hε)
  unfold divisorConstant
  positivity

private theorem small_factor_cost (hε : 0 < ε) {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1-divisorRatio ε)⁻¹ * ((p^e : ℕ) : ℝ)^ε := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have h₀ : 0 ≤ divisorRatio ε := by unfold divisorRatio; positivity
  have hr := divisorRatio_lt hε
  have hc : ((e : ℝ)+1) * divisorRatio ε^e ≤ (1-divisorRatio ε)⁻¹ := by
    calc
      _ = ∑ _j ∈ range (e+1), divisorRatio ε^e := by simp
      _ ≤ ∑ j ∈ range (e+1), divisorRatio ε^j := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_of_le_one h₀ hr.le (Nat.le_of_lt_succ (mem_range.mp hj))
      _ ≤ _ := by
        rw [← tsum_geometric_of_lt_one h₀ hr]
        exact (summable_geometric_of_lt_one h₀ hr).sum_le_tsum _
          fun _ _ => pow_nonneg h₀ _
  have he : divisorRatio ε^e = ((2 : ℝ)^e) ^ (-ε) := by
    rw [divisorRatio, ← Real.rpow_mul_natCast h₂.le, mul_comm,Real.rpow_natCast_mul h₂.le]
  rw [he, Real.rpow_neg (by positivity),← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hc
  rw [Nat.cast_pow]
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (pow_le_pow_left₀ h₂.le hp' e) hε.le)
    (inv_nonneg.mpr (sub_nonneg.mpr hr.le)))

private theorem large_factor_cost (hε : 0 < ε) {p : ℕ} (hp : divisorCut ε < p) (e : ℕ) :
    (e : ℝ) + 1 ≤ ((p^e : ℕ) : ℝ)^ε := by
  have hp' : (2 : ℝ)^(1/ε) < p := Nat.lt_of_floor_lt hp
  have hx : (2 : ℝ) ≤ (p : ℝ)^ε := by
    have H := Real.rpow_le_rpow (by positivity) hp'.le hε.le
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one] at H
    exact H
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
    Real.rpow_mul_natCast (by positivity)]
  have he : (e : ℝ)+1 ≤ (2 : ℝ)^e := by exact_mod_cast Nat.lt_two_pow_self (n := e)
  exact he.trans (pow_le_pow_left₀ (by positivity) hx _)


/-- The subpower bound, uniform over every positive integer. -/
theorem divisor_bound (hε : 0 < ε) {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ℝ) ≤ divisorConstant ε * (n : ℝ)^ε := by
  let c := (1-divisorRatio ε)⁻¹
  have hc : 1 ≤ c := by
    have h₀ : 0 ≤ divisorRatio ε := by unfold divisorRatio; positivity
    rw [show c = 1/(1-divisorRatio ε) by rw [one_div],
      le_div_iff₀ (sub_pos.mpr (divisorRatio_lt hε))]
    linarith
  let g (p : ℕ) := if p ≤ divisorCut ε then c else 1
  have hg : (∏ p ∈ n.primeFactors, g p) ≤ divisorConstant ε := by
    unfold g
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ hc
    have h : n.primeFactors.filter (fun p => p ≤ divisorCut ε) ⊆ range (divisorCut ε + 1) :=
      fun p hp => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hp).2)
    simpa using card_le_card h
  rw [Nat.card_divisors hn, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, g p * ((p^n.factorization p : ℕ) : ℝ)^ε := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      rw [Nat.cast_add,Nat.cast_one]
      unfold g
      split
      · exact small_factor_cost hε (Nat.mem_primeFactors.mp hp).1.two_le _
      next hl =>
        rw [one_mul]
        exact large_factor_cost hε (lt_of_not_ge hl) _
    _ ≤ _ := by
      rw [prod_mul_distrib, ← cast_prod_rpow,
        show (∏ i ∈ n.primeFactors, i ^ n.factorization i) = n from Nat.prod_factorization_pow_eq_self hn]
      exact mul_le_mul_of_nonneg_right hg (by positivity)

end Nilsson.Moment
end
