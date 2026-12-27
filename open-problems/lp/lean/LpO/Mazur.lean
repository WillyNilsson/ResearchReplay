import LpO.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Scalar power estimates for averaging on boxes
The directional smoothing argument is based on Siyuan Li's Lemma 5
in "Uniqueness of snowflake exponents for embeddings between Lp spaces".
-/
noncomputable section
namespace LpO

def maz (p x : ℝ) : ℝ := max x 0 ^ (p/2) - max (-x) 0 ^ (p/2)

variable {p a b L : ℝ}

theorem superpow (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^p+b^p ≤ (a+b)^p := by
  have he {x : ℝ} (hx : 0 ≤ x) : x ^ p = x * x^(p-1) := by
    conv_lhs => rw [show p = 1+(p-1) by ring]
    rw [Real.rpow_add_of_nonneg hx zero_le_one (by linarith),Real.rpow_one]
  rw [he ha,he hb,he (add_nonneg ha hb),add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha (le_add_of_nonneg_right hb)
      (by linarith)) ha)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb (le_add_of_nonneg_left ha)
      (by linarith)) hb)

theorem power_lip (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    b^p-a^p ≤ p*L^(p-1)*(b-a) := by
  rcases hab.eq_or_lt with he|hl
  · simp [he]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x ↦ x^p) (fun x ↦ p*x^(p-1))
    hl (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
    (fun _ _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp))
  change p*c^(p-1) = (b^p-a^p)/(b-a) at he
  rw [← div_le_iff₀ (sub_pos.mpr hl),← he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha.trans hc.1.le)
    (hc.2.le.trans hb) (by linarith)) (by linarith)

theorem positive_lip (hp : 1 ≤ p) (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |max a 0 ^ p - max b 0 ^ p| ≤ p*L^(p-1)*|a-b| := by
  have hl := (abs_nonneg _).trans ha
  have h₁ := max_le (le_trans (le_abs_self a) ha) hl
  have h₂ := max_le (le_trans (le_abs_self b) hb) hl
  have h₀ : 0 ≤ p*L^(p-1) := mul_nonneg (by linarith) (Real.rpow_nonneg hl _)
  have he : |max a 0 - max b 0| ≤ |a-b| := abs_max_sub_max_le_abs _ _ _
  apply le_trans _ (mul_le_mul_of_nonneg_left he h₀)
  rcases le_total (max a 0) (max b 0) with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow
      (le_max_right _ _) h (by linarith))),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact power_lip hp (le_max_right _ _) h h₂
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (le_max_right _ _) h (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact power_lip hp (le_max_right _ _) h h₁

theorem maz_upper (hp : 2 ≤ p) (ha : |a| ≤ L) (hb : |b| ≤ L) :
    (maz p a - maz p b)^2 ≤ p^2 * L^(p-2) * (a-b)^2 := by
  have hl := (abs_nonneg _).trans ha
  have h₁ := positive_lip (by linarith : 1 ≤ p/2) ha hb
  have h₂ := positive_lip (a := -a) (b := -b) (by linarith : 1 ≤ p/2)
    (by simpa using ha) (by simpa using hb)
  rw [neg_sub_neg,abs_sub_comm b a] at h₂
  have he : |maz p a - maz p b| ≤ p*L^(p/2-1)*|a-b| := by
    unfold maz
    rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,mul_pow,sq_abs,← Real.rpow_mul_natCast hl,
    show (p/2-1)*(↑(2:ℕ):ℝ) = p-2 by push_cast; ring] at hh
  exact hh

theorem power_inc (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b-a)^p ≤ b^p-a^p := by
  have hh := superpow hp (sub_nonneg.mpr hab) ha
  rwa [sub_add_cancel, ← le_sub_iff_add_le] at hh

theorem maz_lower_aux (hp : 2 ≤ p) (hab : a ≤ b) :
    (|b-a|/2)^(p/2) ≤ maz p b - maz p a := by
  have h₁ := max_le_max hab (le_refl (0:ℝ))
  have h₂ := max_le_max (neg_le_neg hab) (le_refl (0:ℝ))
  have h₃ := power_inc (by linarith : 1 ≤ p/2) (le_max_right _ _) h₁
  have h₄ := power_inc (by linarith : 1 ≤ p/2) (le_max_right _ _) h₂
  have h₅ := Real.rpow_nonneg (sub_nonneg.mpr h₁) (p/2)
  have h₆ := Real.rpow_nonneg (sub_nonneg.mpr h₂) (p/2)
  have he (t : ℝ) : max t 0 - max (-t) 0 = t := by
    rcases le_total 0 t with hh|hh
    · rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),sub_zero]
    · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh),zero_sub,neg_neg]
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  unfold maz
  rcases le_total ((b-a)/2) (max b 0 - max a 0) with h|h
  · have := Real.rpow_le_rpow (by linarith : 0 ≤ (b-a)/2) h (by linarith : 0 ≤ p/2)
    linarith
  · have := Real.rpow_le_rpow (by linarith : 0 ≤ (b-a)/2)
      (by linarith [he a,he b] : (b-a)/2 ≤ max (-a) 0 - max (-b) 0) (by linarith : 0 ≤ p/2)
    linarith

theorem maz_lower (hp : 2 ≤ p) (a b : ℝ) :
    |a-b|^p ≤ (2:ℝ)^p * (maz p a - maz p b)^2 := by
  have he : (|a-b|/2)^(p/2) ≤ |maz p a - maz p b| := by
    rcases le_total b a with h|h
    · exact (maz_lower_aux hp h).trans (le_abs_self _)
    · rw [abs_sub_comm a b, abs_sub_comm (maz p a)]
      exact (maz_lower_aux hp h).trans (le_abs_self _)
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [sq_abs,← Real.rpow_mul_natCast (by positivity : 0 ≤ |a-b|/2),
    show (p/2)*(↑(2:ℕ):ℝ) = p by push_cast; ring,Real.div_rpow (abs_nonneg _) (by norm_num)] at hh
  exact (div_le_iff₀' (by positivity)).mp hh

end LpO
