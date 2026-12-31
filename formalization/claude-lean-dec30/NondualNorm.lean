-- Module: NondualNorm
-- Elementary arithmetic for the characteristic-233 example in the real quadratic field
-- Q(√229), with ε = (15+√229)/2. Ideal-class consequences are outside the scope of this file.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace NondualNorm

/-- The fundamental unit ε = (15 + √229)/2. -/
noncomputable def eps : ℝ := (15 + Real.sqrt 229) / 2

lemma sqrt229_sq : Real.sqrt 229 * Real.sqrt 229 = 229 :=
  Real.mul_self_sqrt (by norm_num)

lemma sqrt229_pos : 0 < Real.sqrt 229 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt229_lt : Real.sqrt 229 < 16 := by
  nlinarith [sqrt229_sq, sqrt229_pos]

lemma sqrt229_gt : 15 < Real.sqrt 229 := by
  nlinarith [sqrt229_sq, sqrt229_pos]

lemma eps_pos : 0 < eps := by
  unfold eps; linarith [sqrt229_pos]

lemma one_lt_eps : 1 < eps := by
  unfold eps; linarith [sqrt229_gt]

lemma twelve_eps_lt : 12 * eps < 229 := by
  unfold eps; linarith [sqrt229_lt]

/-- Key numerical inequality: 2√(3ε) < √229. -/
lemma bound_lt : 2 * Real.sqrt (3 * eps) < Real.sqrt 229 := by
  have h3 : Real.sqrt (3 * eps) * Real.sqrt (3 * eps) = 3 * eps :=
    Real.mul_self_sqrt (by linarith [eps_pos])
  have h0 : 0 ≤ Real.sqrt (3 * eps) := Real.sqrt_nonneg _
  by_contra h
  push_neg at h
  have := mul_le_mul h h sqrt229_pos.le (by linarith)
  nlinarith [sqrt229_sq, twelve_eps_lt]

/-- If both real embeddings of x + y√229 are bounded by 2√(3ε), then y = 0. -/
theorem y_eq_zero (x y : ℤ)
    (h1 : |(x : ℝ) + (y : ℝ) * Real.sqrt 229| ≤ 2 * Real.sqrt (3 * eps))
    (h2 : |(x : ℝ) - (y : ℝ) * Real.sqrt 229| ≤ 2 * Real.sqrt (3 * eps)) :
    y = 0 := by
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have hb := bound_lt
  have hp := sqrt229_pos
  have hup : (y : ℝ) * Real.sqrt 229 < Real.sqrt 229 := by linarith
  have hlo : -Real.sqrt 229 < (y : ℝ) * Real.sqrt 229 := by linarith
  have hy1 : (y : ℝ) < 1 := by
    by_contra h
    push_neg at h
    nlinarith
  have hy2 : (-1 : ℝ) < y := by
    by_contra h
    push_neg at h
    nlinarith
  have e1 : y < 1 := by exact_mod_cast hy1
  have e2 : -1 < y := by exact_mod_cast hy2
  omega

-- Scope: the norm obstruction. There are no integers x, y with x² − 229 y² = ±12 such that
-- both |x + y√229| and |x − y√229| are at most 2√(3ε). (This is the statement that no
-- α = (x + y√229)/2 of norm ±3 has both real absolute values ≤ √(3ε).)
theorem no_norm_twelve :
    ¬ ∃ x y : ℤ, (x ^ 2 - 229 * y ^ 2 = 12 ∨ x ^ 2 - 229 * y ^ 2 = -12) ∧
      |(x : ℝ) + (y : ℝ) * Real.sqrt 229| ≤ 2 * Real.sqrt (3 * eps) ∧
      |(x : ℝ) - (y : ℝ) * Real.sqrt 229| ≤ 2 * Real.sqrt (3 * eps) := by
  rintro ⟨x, y, hn, h1, h2⟩
  have hy := y_eq_zero x y h1 h2
  subst hy
  rcases hn with hn | hn
  · have hx1 : x ≤ 3 := by nlinarith
    have hx2 : -3 ≤ x := by nlinarith
    interval_cases x <;> norm_num at hn
  · nlinarith [sq_nonneg x]

-- Scope: the unit-balancing step. For positive reals α, β with αβ = 3 there is an integer k
-- with α ε^k ≤ √(3ε) and β ε^(-k) ≤ √(3ε).
theorem balance (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hab : α * β = 3) :
    ∃ k : ℤ, α * eps ^ k ≤ Real.sqrt (3 * eps) ∧
      β * eps ^ (-k) ≤ Real.sqrt (3 * eps) := by
  have hε := eps_pos
  have hε1 := one_lt_eps
  have hs0 : 0 < Real.sqrt (3 * eps) := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt (3 * eps) * Real.sqrt (3 * eps) = 3 * eps :=
    Real.mul_self_sqrt (by linarith)
  have hL : 0 < Real.log eps := Real.log_pos hε1
  have hlogs : Real.log (Real.sqrt (3 * eps)) + Real.log (Real.sqrt (3 * eps))
      = Real.log 3 + Real.log eps := by
    rw [← Real.log_mul hs0.ne' hs0.ne', hss, Real.log_mul (by norm_num) hε.ne']
  have hlogab : Real.log α + Real.log β = Real.log 3 := by
    rw [← Real.log_mul hα.ne' hβ.ne', hab]
  obtain ⟨k, hk⟩ : ∃ k : ℤ,
      k = ⌊(Real.log (Real.sqrt (3 * eps)) - Real.log α) / Real.log eps⌋ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ (Real.log (Real.sqrt (3 * eps)) - Real.log α) / Real.log eps := by
    rw [hk]; exact Int.floor_le _
  have hk2 : (Real.log (Real.sqrt (3 * eps)) - Real.log α) / Real.log eps < (k : ℝ) + 1 := by
    rw [hk]; exact Int.lt_floor_add_one _
  have htL : (Real.log (Real.sqrt (3 * eps)) - Real.log α) / Real.log eps * Real.log eps
      = Real.log (Real.sqrt (3 * eps)) - Real.log α := by
    field_simp
  have hpk : 0 < eps ^ k := by unfold eps; positivity
  have hpk' : 0 < eps ^ (-k) := by unfold eps; positivity
  refine ⟨k, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (mul_pos hα hpk) hs0, Real.log_mul hα.ne' hpk.ne',
      Real.log_zpow]
    have := mul_le_mul_of_nonneg_right hk1 hL.le
    linarith
  · rw [← Real.log_le_log_iff (mul_pos hβ hpk') hs0, Real.log_mul hβ.ne' hpk'.ne',
      Real.log_zpow]
    push_cast
    have := mul_lt_mul_of_pos_right hk2 hL
    rw [add_mul, one_mul] at this
    linarith

-- Scope: exact norm identities used in the class-group verification.
theorem norm_identities :
    ((11 : ℤ) ^ 2 - 229 = 4 * (-27)) ∧
    ((55 : ℤ) ^ 2 - 229 = 4 * (3 * 233)) ∧
    ((15 : ℤ) ^ 2 - 229 = 4 * (-1)) ∧
    ¬ (3 : ℤ) ∣ 11 ∧
    eps * ((Real.sqrt 229 - 15) / 2) = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, ?_⟩
  unfold eps
  linear_combination (1 / 4 : ℝ) * sqrt229_sq

-- Scope: the norm form identity (x + y√229)(x − y√229) = x² − 229 y².
theorem norm_form (x y : ℤ) :
    ((x : ℝ) + (y : ℝ) * Real.sqrt 229) * ((x : ℝ) - (y : ℝ) * Real.sqrt 229)
      = (x : ℝ) ^ 2 - 229 * (y : ℝ) ^ 2 := by
  linear_combination (-(y : ℝ) ^ 2) * sqrt229_sq

-- Scope: the valuation difference and the divisibility criterion 3 ∣ 760 s ↔ 3 ∣ s.
theorem valuation_difference (s : ℤ) : 152 * s * 19 - 152 * s * 14 = 760 * s := by
  ring

theorem three_dvd_iff (s : ℤ) : (3 : ℤ) ∣ 760 * s ↔ (3 : ℤ) ∣ s := by
  omega

#print axioms NondualNorm.y_eq_zero
#print axioms NondualNorm.no_norm_twelve
#print axioms NondualNorm.balance
#print axioms NondualNorm.norm_identities
#print axioms NondualNorm.norm_form
#print axioms NondualNorm.valuation_difference
#print axioms NondualNorm.three_dvd_iff

end NondualNorm
