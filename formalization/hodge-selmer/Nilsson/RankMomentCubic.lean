module

public import Nilsson.RankMomentPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Three frame moments suffice for positive density of full rank,
uniformly even in the square case. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Sieve
open Finset AllRanks Frames
open scoped Classical

theorem cubic (z : ℕ) :
    21 - 21 * (ways 2 z 1 : ℝ) + 7 * ways 2 z 2 - ways 2 z 3 ≤
      if z = 0 then 21 else 0 := by
  have h₀ : cutoff 2 z 0 = 1 := by simp [cutoff]
  have h₁ := cutoff_step 2 le_rfl z 0
  have h₂ := cutoff_step 2 le_rfl z 1
  have h₃ := cutoff_step 2 le_rfl z 2
  have h : (if z = 0 then -(21:ℝ) else 0) ≤ cutoff 2 z 3 := by
    split
    next hz =>
      rw [hz,cutoff_zero]
      norm_num [scale,prod_range_succ]
    next hz => exact cutoff_nonnegative 2 le_rfl (Nat.pos_of_ne_zero hz) 3
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.reducePow] at h₁ h₂ h₃
  split
  next hz => rw [ite_eq_left hz] at h; linarith
  next hz => rw [ite_eq_right hz] at h; linarith

variable {Ω : Type*} [Fintype Ω]

theorem cubic_mass (z : Ω → ℕ) (w : Ω → ℝ) (pos : ∀ a, 0 ≤ w a) :
    21 * (∑ a, w a) - 21 * moment 2 z w 1 + 7 * moment 2 z w 2 - moment 2 z w 3 ≤
      21 * mass w (fun a => z a = 0) := by
  unfold mass moment
  rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  have h := mul_le_mul_of_nonneg_left (cubic (z a)) (pos a)
  split
  next hz => rw [ite_eq_left hz] at h; linarith
  next hz => rw [ite_eq_right hz] at h; linarith

def model (m n d : ℕ) (t : ℝ) := t / 2^(d*n) * ways 2 m d

theorem model_upper {m n : ℕ} (hmn : m ≤ n) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    model m n d t ≤ t := by
  rw [model,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ ht
  exact_mod_cast (ways_upper 2 m d).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_right d hmn).trans_eq (Nat.mul_comm n d)))

theorem model_pair {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    3 * model m n 1 t - 2*t ≤ model m n 2 t := by
  have hm : (2:ℝ)^m ≤ 2^n := pow_le_pow_right₀ (by norm_num) hmn
  have h : 0 ≤ (2^n - (2:ℝ)^m) * (2*2^n - 2^m + 3) + 2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by linarith [show (0:ℝ) ≤ 2^n by positivity]))
      (by norm_num)
  rw [model,model,ways_real 2 le_rfl,ways_real 2 le_rfl,one_mul,mul_comm 2 n,pow_mul]
  norm_num [prod_range_succ]
  field_simp
  linarith [mul_nonneg ht h]

theorem moment_cost {m d : ℕ} (hd : d ≤ 3) {ε : ℝ} (hε : 0 ≤ ε) :
    ε * ways 2 m d ≤ ε * 2^(3*m) := by
  apply mul_le_mul_of_nonneg_left _ hε
  exact_mod_cast (ways_upper 2 m d).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left m hd).trans_eq (Nat.mul_comm m 3)))

theorem three_moments (z : Ω → ℕ) (w : Ω → ℝ) (pos : ∀ a, 0 ≤ w a)
    {m n : ℕ} (hmn : m ≤ n) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ j ≤ 3, |moment 2 z w j - model m n j (∑ a, w a)| ≤ ε * ways 2 m j) :
    6 * (∑ a, w a) ≤ 21 * mass w (fun a => z a = 0) + 29 * (ε * 2^(3*m)) := by
  have ht := sum_nonneg (s := univ) (fun a _ => pos a)
  have he (j : ℕ) (hj : j ≤ 3) := abs_le.mp ((h j hj).trans (moment_cost hj hε))
  linarith only [cubic_mass z w pos,model_upper hmn 3 ht,model_pair hmn ht,
    (he 1 (by decide)).2,(he 2 (by decide)).1,(he 3 le_rfl).2]

end Nilsson.Sampling.Sieve
end
