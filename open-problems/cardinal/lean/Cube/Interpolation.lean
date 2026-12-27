import Cube.Imports
import Mathlib.Analysis.SpecificLimits.Normed

/-! Interpolation between a high-rank bound and a bound with arbitrarily
fast decay in the codimension. -/

namespace Cube

open Filter Finset
open scoped Topology

noncomputable section

theorem choose_parameters {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ (s b : ℝ) (k : ℕ), 0 < s ∧ 0 < b ∧ b < 1 ∧ s * (1+b) < 1 ∧
      16 * η^k < s^(k+1) := by
  obtain ⟨s, hs, hs'⟩ := exists_between hη'
  have hu := hη.trans hs
  let b := (1-s)/2
  have hb : 0 < b := by unfold b; linarith
  have hb' : b < 1 := by unfold b; linarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hη.le hu.le) ((div_lt_one hu).mpr hs)
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const (by positivity : 0 < s/16)).exists
  refine ⟨s, b, k, hu, hb, hb', by unfold b; nlinarith, ?_⟩
  rw [div_pow] at hk
  have he := (div_lt_iff₀ (by positivity : 0 < s^k)).mp hk
  rw [pow_succ]
  linarith

theorem absorb_polynomial {s η : ℝ} (hs : 0 < s) (hη : 0 < η) {k : ℕ}
    (hk : 16 * η^k < s^(k+1)) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (16 * η^k)^n * (2*n : ℝ)^d ≤ (s^(k+1))^n := by
  have hp : 0 < s^(k+1) := by positivity
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one d
    (by positivity : 0 ≤ (16*η^k) / s^(k+1)) ((div_lt_one hp).mpr hk)).const_mul ((2 : ℝ)^d)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at hn
  rw [mul_pow]
  exact le_of_eq_of_le (by ring) hn.le

theorem blend {s b η X A : ℝ} (hs : 0 < s) (hb : 0 < b) (hη : 0 < η)
    (hx : 0 ≤ X) (ha : 0 ≤ A) {n j k d : ℕ}
    (hp : (16 * η^k)^n * (2*n : ℝ)^d ≤ (s^(k+1))^n)
    (h₁ : X ≤ η^n * A)
    (h₂ : X ≤ A * (16^n * (2*n : ℝ)^d * (b^(k+1))^(n-j))) :
    X ≤ s^n * b^(n-j) * A := by
  apply (pow_le_pow_iff_left₀ hx (by positivity) (Nat.succ_ne_zero k)).mp
  calc
    X^(k+1) = X^k * X := pow_succ _ _
    _ ≤ (η^n * A)^k * (A * (16^n * (2*n : ℝ)^d * (b^(k+1))^(n-j))) :=
      mul_le_mul (pow_le_pow_left₀ hx h₁ _) h₂ hx (by positivity)
    _ = ((16 * η^k)^n * (2*n : ℝ)^d) * (b^(k+1))^(n-j) * A^(k+1) := by
      rw [mul_pow, mul_pow (16 : ℝ), pow_succ A, ← pow_mul η, ← pow_mul η,
        Nat.mul_comm n k]
      ring
    _ ≤ ((s^(k+1))^n) * (b^(k+1))^(n-j) * A^(k+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
    _ = (s^n * b^(n-j) * A)^(k+1) := by
      rw [mul_pow, mul_pow, ← pow_mul s, ← pow_mul s, ← pow_mul b, ← pow_mul b,
        Nat.mul_comm n (k+1), Nat.mul_comm (n-j) (k+1)]

def envelope (s b : ℝ) (n j : ℕ) : ℝ :=
  s^n * b^((n-1)-j) + if j = n-1 then 1/16 else 0

theorem envelope_sum {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    {n : ℕ} (ht : (s*(1+b))^n ≤ 1/16) :
    ∑ j ∈ range (n-1+1), envelope s b n j * ((n-1).choose j : ℝ) ≤ 1/8 := by
  have hbin : ∑ j ∈ range (n-1+1), b^(n-1-j) * ((n-1).choose j : ℝ) = (1+b)^(n-1) := by
    simpa using (add_pow (1 : ℝ) b (n-1)).symm
  have he : s^n * (1+b)^(n-1) ≤ 1/16 := by
    rw [mul_pow] at ht
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+b) (Nat.sub_le n 1)) (by positivity)).trans ht
  simp only [envelope, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hbin,
    ite_mul, zero_mul, sum_ite_eq']
  simp
  linarith

end
end Cube
