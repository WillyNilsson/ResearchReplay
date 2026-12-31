import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GrowthRatios

/-- The numerical constant: `log 16 ≤ 3`, via `16 ≤ (1 + 3/20)^20 ≤ exp 3`. -/
theorem log_sixteen_le_three : Real.log 16 ≤ 3 := by
  have h16 : (16:ℝ) ≤ Real.exp 3 := by
    have h1 : Real.exp 3 = Real.exp (3/20) ^ 20 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (1 + 3/20 : ℝ) ≤ Real.exp (3/20) := by
      linarith [Real.add_one_le_exp (3/20 : ℝ)]
    have h3 : (1 + 3/20 : ℝ)^20 ≤ Real.exp (3/20) ^ 20 := by gcongr
    have h4 : (16:ℝ) ≤ (1 + 3/20)^20 := by norm_num
    rw [h1]; linarith
  calc Real.log 16 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h16
    _ = 3 := Real.log_exp 3

/-- Scope: the final step of §4 of the manuscript. For positive moments `A`
with nondecreasing ratios `A (i+1) / A i`, from `e^{-4D} F ≤ A m` and
`A ⌊m/2⌋ ≤ 16^D F` (with `F > 0`) we derive `m (1 - A (m+1)/A m) ≤ 14 D`,
i.e. `Δ_m / B ≤ 14 D / m`. The telescoping inequality and the constant
`4 + log 16 ≤ 7` are proved here; the packing estimates themselves are the
hypotheses `hlow`, `hup`. -/
theorem growth_ratio_bound (A : ℕ → ℝ) (hA : ∀ i, 0 < A i)
    (hmono : ∀ i, A (i+1) / A i ≤ A (i+2) / A (i+1))
    (F : ℝ) (hF : 0 < F) (m D : ℕ) (hm : 0 < m) (hD : 0 < D)
    (hlow : Real.exp (-4 * (D:ℝ)) * F ≤ A m)
    (hup : A (m/2) ≤ (16:ℝ)^D * F) :
    (m:ℝ) * (1 - A (m+1) / A m) ≤ 14 * D := by
  set r := A (m+1) / A m with hr
  have hrpos : 0 < r := div_pos (hA _) (hA _)
  have hmon : Monotone (fun i => A (i+1) / A i) :=
    monotone_nat_of_le_succ (fun i => by
      show A (i+1) / A i ≤ A (i+1+1) / A (i+1)
      exact hmono i)
  have key : ∀ k, m/2 + k ≤ m → A (m/2 + k) ≤ r^k * A (m/2) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : A (m/2+k+1) / A (m/2+k) ≤ r := hmon (show m/2+k ≤ m by omega)
      have hpos := hA (m/2+k)
      have h3 : A (m/2+(k+1)) = A (m/2+k+1) / A (m/2+k) * A (m/2+k) := by
        rw [div_mul_cancel₀ _ hpos.ne']; rfl
      rw [h3, pow_succ]
      calc A (m/2+k+1) / A (m/2+k) * A (m/2+k) ≤ r * A (m/2+k) :=
            mul_le_mul_of_nonneg_right h2 hpos.le
        _ ≤ r * (r^k * A (m/2)) := mul_le_mul_of_nonneg_left h1 hrpos.le
        _ = r^k * r * A (m/2) := by ring
  have hn := key (m - m/2) (by omega)
  have hml : m/2 + (m - m/2) = m := by omega
  rw [hml] at hn
  have h1 : Real.exp (-4 * (D:ℝ)) * F ≤ (r ^ (m - m/2) * (16:ℝ)^D) * F := by
    calc Real.exp (-4 * (D:ℝ)) * F ≤ A m := hlow
      _ ≤ r^(m - m/2) * A (m/2) := hn
      _ ≤ r^(m - m/2) * ((16:ℝ)^D * F) :=
          mul_le_mul_of_nonneg_left hup (pow_nonneg hrpos.le _)
      _ = (r ^ (m - m/2) * (16:ℝ)^D) * F := by ring
  have hE := le_of_mul_le_mul_right h1 hF
  have hL := Real.log_le_log (Real.exp_pos _) hE
  rw [Real.log_exp, Real.log_mul (pow_ne_zero _ hrpos.ne') (by norm_num),
    Real.log_pow, Real.log_pow] at hL
  have h16 := log_sixteen_le_three
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  have hDlog : (D:ℝ) * Real.log 16 ≤ 3 * D := by nlinarith
  have hlog : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hrpos
  have hN0 : (0:ℝ) ≤ ((m - m/2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn2 : (m:ℝ) ≤ 2 * ((m - m/2 : ℕ) : ℝ) := by
    have : m ≤ 2 * (m - m/2) := by omega
    exact_mod_cast this
  have h7 : ((m - m/2 : ℕ) : ℝ) * (1 - r) ≤ 7 * D := by
    have h8 : ((m - m/2 : ℕ) : ℝ) * (1 - r) ≤ ((m - m/2 : ℕ) : ℝ) * (-Real.log r) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0
    nlinarith
  rcases le_total 0 (1 - r) with h | h
  · have := mul_le_mul_of_nonneg_right hn2 h
    nlinarith
  · have h9 : (m:ℝ) * (1 - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith

end GrowthRatios

#print axioms GrowthRatios.growth_ratio_bound
