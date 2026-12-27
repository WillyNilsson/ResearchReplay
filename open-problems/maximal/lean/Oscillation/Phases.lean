import Oscillation.Basic

namespace Oscillation
noncomputable section
open Real

def shift (i : Fin 4) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then π else if i.val = 2 then π / 2 else -(π / 2)

def wave (a v : ℝ) (i : Fin 4) : ℝ := 1 + a * cos (v + shift i)

lemma wave_bounds {a : ℝ} (ha : |a| ≤ 1) (v : ℝ) (i : Fin 4) :
    0 ≤ wave a v i ∧ wave a v i ≤ 2 := by
  have h := abs_le.mp (show |a * cos (v + shift i)| ≤ 1 by
    rw [abs_mul]
    exact (mul_le_mul ha (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num))
  unfold wave
  constructor <;> linarith

lemma wave_mean (a v : ℝ) : mean (wave a v) = 1 := by
  norm_num [mean, Fin.sum_univ_succ, wave, shift, Real.cos_add]
  ring

lemma wave_two (a v : ℝ) :
    mean (fun i ↦ wave a v i ^ 2) = 1 + a ^ 2 / 2 := by
  norm_num [mean, Fin.sum_univ_succ, wave, shift, Real.cos_add]
  linear_combination a ^ 2 / 2 * Real.sin_sq_add_cos_sq v

lemma wave_four {a : ℝ} (ha : |a| ≤ 1) (v : ℝ) :
    mean (fun i ↦ wave a v i ^ 4) ≤ (1 + a ^ 2 / 2) ^ 8 := by
  have a2 : a ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp ha |>.1, abs_le.mp ha |>.2]
  have z : cos v ^ 4 + sin v ^ 4 ≤ 1 := by
    calc
      _ ≤ (sin v ^ 2 + cos v ^ 2) ^ 2 := by nlinarith [sq_nonneg (sin v * cos v)]
      _ = 1 := by rw [Real.sin_sq_add_cos_sq, one_pow]
  calc
    _ = 1 + 3 * a ^ 2 + a ^ 4 / 2 * (cos v ^ 4 + sin v ^ 4) := by
      norm_num [mean, Fin.sum_univ_succ, wave, shift, Real.cos_add]
      linear_combination 3 * a ^ 2 * Real.sin_sq_add_cos_sq v
    _ ≤ 1 + 4 * a ^ 2 := by
      have h := mul_le_mul_of_nonneg_left z (sq_nonneg (a^2))
      nlinarith [mul_le_mul_of_nonneg_left a2 (sq_nonneg a)]
    _ ≤ (1 + a ^ 2 / 2) ^ 8 := by
      have h := one_add_mul_le_pow (show (-2:ℝ) ≤ a ^ 2 / 2 by nlinarith) 8
      norm_num at h
      linarith

def score {k : ℕ} (a : ℝ) (v : Fin k → ℝ) (w : Fin k → Fin 4) : ℝ :=
  ∏ i, wave a (v i) (w i)

lemma score_nonneg {k : ℕ} {a : ℝ} (ha : |a| ≤ 1) (v : Fin k → ℝ) (w : Fin k → Fin 4) :
    0 ≤ score a v w :=
  Finset.prod_nonneg fun _ _ ↦ (wave_bounds ha _ _).1

lemma score_mean {k : ℕ} (a : ℝ) (v : Fin k → ℝ) : mean (score a v) = 1 := by
  rw [show score a v = fun w ↦ ∏ i, wave a (v i) (w i) from rfl,
    mean_prod (fun i ↦ wave a (v i))]
  simp [wave_mean]

lemma score_two {k : ℕ} (a : ℝ) (v : Fin k → ℝ) :
    mean (fun w ↦ score a v w ^ 2) = (1 + a ^ 2 / 2) ^ k := by
  simp only [score, ← Finset.prod_pow]
  rw [mean_prod (fun i w ↦ wave a (v i) w ^ 2)]
  simp [wave_two]

lemma score_four {k : ℕ} {a : ℝ} (ha : |a| ≤ 1) (v : Fin k → ℝ) :
    mean (fun w ↦ score a v w ^ 4) ≤ ((1 + a ^ 2 / 2) ^ k) ^ 8 := by
  simp only [score, ← Finset.prod_pow]
  rw [mean_prod (fun i w ↦ wave a (v i) w ^ 4)]
  calc
    _ ≤ ∏ _i : Fin k, ((1 + a ^ 2 / 2) ^ 8) :=
      Finset.prod_le_prod (fun _ _ ↦ mean_nonneg fun _ ↦ by positivity)
        (fun _ _ ↦ wave_four ha _)
    _ = _ := by simp [← pow_mul, Nat.mul_comm]

end
end Oscillation

