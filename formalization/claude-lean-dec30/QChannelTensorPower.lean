import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QChannelTensorPower

Loss-removal passage and the prefix bound from Lemma `mass`
(channels.tex, lines 249–296).

* `le_of_pow_le_const_mul_pow`: elementary growth step. If
  `x^m ≤ C * b^m` holds for all `m ≥ 1`, with `C > 0` fixed, then `x ≤ b`.
  The case `b = 0` is allowed.
* `loss_removal`: the step "the prefactor disappears on taking roots,
  then send θ up to u", using only a left-sided limit at `u`.
* `prefix_term_bound` and `prefix_power_sum_bound`: the finite prefix-sum
  estimates `λ_j ≤ j^(θ-1) b` and the bound for `∑ λ_j^α`.
-/

namespace QChannelTensorPower

open Finset

/-- Elementary growth: a fixed constant `C > 0` with `x^m ≤ C b^m` for every
`m ≥ 1` forces `x ≤ b`. The case `b = 0` is included. -/
theorem le_of_pow_le_const_mul_pow {x b C : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hC : 0 < C) (h : ∀ m : ℕ, 1 ≤ m → x ^ m ≤ C * b ^ m) : x ≤ b := by
  by_contra hlt
  push_neg at hlt
  have hxpos : 0 < x := lt_of_le_of_lt hb hlt
  have hx0 : x ≠ 0 := hxpos.ne'
  have hr0 : 0 ≤ b / x := div_nonneg hb hx
  have hr1 : b / x < 1 := (div_lt_one hxpos).mpr hlt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC) hr1
  have hstep : (b / x) ^ (n + 1) ≤ (b / x) ^ n :=
    pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ n)
  have hlt2 : C * (b / x) ^ (n + 1) < 1 := by
    have h1 : (b / x) ^ (n + 1) < C⁻¹ := lt_of_le_of_lt hstep hn
    have h2 := mul_lt_mul_of_pos_left h1 hC
    rwa [mul_inv_cancel₀ hC.ne'] at h2
  have hxn : 0 < x ^ (n + 1) := pow_pos hxpos _
  have heq : C * b ^ (n + 1) = C * (b / x) ^ (n + 1) * x ^ (n + 1) := by
    rw [div_pow]
    field_simp
  have h3 := h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have h4 : C * (b / x) ^ (n + 1) * x ^ (n + 1) < 1 * x ^ (n + 1) :=
    mul_lt_mul_of_pos_right hlt2 hxn
  linarith

/-- Loss removal (scope: the passage "the prefactor disappears on taking roots.
Now send θ up to u"). For each fixed `θ ∈ (0,u)` there is one constant
`C(θ) > 0`, uniform in `m`. `B` is nonnegative on `(0,u]` and only left
continuity at `u` is assumed. -/
theorem loss_removal {x u : ℝ} {B : ℝ → ℝ} (hx : 0 ≤ x) (hu : 0 < u)
    (hB : ∀ θ, 0 < θ → θ ≤ u → 0 ≤ B θ)
    (hcont : ContinuousWithinAt B (Set.Iio u) u)
    (hbound : ∀ θ, 0 < θ → θ < u →
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → x ^ m ≤ C * (B θ) ^ m) :
    x ≤ B u := by
  have hstep : ∀ θ, 0 < θ → θ < u → x ≤ B θ := by
    intro θ h0 h1
    obtain ⟨C, hC, hm⟩ := hbound θ h0 h1
    exact le_of_pow_le_const_mul_pow hx (hB θ h0 h1.le) hC hm
  by_contra hlt
  push_neg at hlt
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.continuousWithinAt_iff.mp hcont (x - B u) (by linarith)
  obtain ⟨θ, ha, hb, hθu⟩ : ∃ θ : ℝ, u / 2 ≤ θ ∧ u - δ / 2 ≤ θ ∧ θ < u :=
    ⟨max (u / 2) (u - δ / 2), le_max_left _ _, le_max_right _ _,
      max_lt (by linarith) (by linarith)⟩
  have hdist : dist θ u < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  have h2 := hδ' (show θ ∈ Set.Iio u from hθu) hdist
  rw [Real.dist_eq] at h2
  have h3 := (abs_lt.mp h2).2
  have h4 := hstep θ (by linarith) hθu
  linarith

/-- Prefix bound (scope: `λ_j ≤ j^(θ-1) b`, 1-indexed). The sequence is
decreasing on `1..N` and its prefix sums obey `∑_{i ≤ j} a_i ≤ j^θ b`. -/
theorem prefix_term_bound {N : ℕ} {a : ℕ → ℝ} {θ b : ℝ}
    (hdec : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → a j ≤ a i)
    (hpre : ∀ j, 1 ≤ j → j ≤ N → ∑ i ∈ Finset.Icc 1 j, a i ≤ (j : ℝ) ^ θ * b)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    a j ≤ (j : ℝ) ^ (θ - 1) * b := by
  have h1 : ∑ i ∈ Finset.Icc 1 j, a j ≤ ∑ i ∈ Finset.Icc 1 j, a i :=
    Finset.sum_le_sum (fun i hi => by
      have hi' := Finset.mem_Icc.mp hi
      exact hdec i j hi'.1 hi'.2 hjN)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
  have h2 := hpre j hj1 hjN
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_sub_one hjpos.ne', div_mul_eq_mul_div, le_div_iff₀ hjpos]
  have := mul_comm (a j) (j : ℝ)
  linarith

/-- Power-sum bound (scope: "summation of αth powers", finite version).
`∑_{j=1}^N a_j^α ≤ (∑_{j=1}^N j^(-α(1-θ))) b^α` for `α ≥ 0`. -/
theorem prefix_power_sum_bound {N : ℕ} {a : ℕ → ℝ} {θ b α : ℝ}
    (hnonneg : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ a i)
    (hdec : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → a j ≤ a i)
    (hpre : ∀ j, 1 ≤ j → j ≤ N → ∑ i ∈ Finset.Icc 1 j, a i ≤ (j : ℝ) ^ θ * b)
    (hα : 0 ≤ α) :
    ∑ j ∈ Finset.Icc 1 N, (a j) ^ α ≤
      (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-α * (1 - θ))) * b ^ α := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hterm := prefix_term_bound hdec hpre hj'.1 hj'.2
  have ha0 := hnonneg j hj'.1 hj'.2
  have hp : 0 < (j : ℝ) ^ (θ - 1) := Real.rpow_pos_of_pos hjpos _
  have hb0 : 0 ≤ b := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hp hneg
    linarith
  calc (a j) ^ α ≤ ((j : ℝ) ^ (θ - 1) * b) ^ α := Real.rpow_le_rpow ha0 hterm hα
    _ = ((j : ℝ) ^ (θ - 1)) ^ α * b ^ α := Real.mul_rpow hp.le hb0
    _ = (j : ℝ) ^ (-α * (1 - θ)) * b ^ α := by
        rw [← Real.rpow_mul hjpos.le, show (θ - 1) * α = -α * (1 - θ) by ring]

end QChannelTensorPower

#print axioms QChannelTensorPower.le_of_pow_le_const_mul_pow
#print axioms QChannelTensorPower.loss_removal
#print axioms QChannelTensorPower.prefix_term_bound
#print axioms QChannelTensorPower.prefix_power_sum_bound
