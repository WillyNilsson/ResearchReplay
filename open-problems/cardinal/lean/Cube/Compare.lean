import Cube.Angles

/-! Quadratic estimate on one group of equal coordinates. -/

namespace Cube.Flux

open Real
noncomputable section

variable {θ a b : ℝ} {m : ℕ}

def quota (m : ℕ) (a b : ℝ) : ℝ :=
  if m = 1 then (a-b)^2 else a^2+b^2

lemma diag_coef (h : Angle θ) (hm : 0 < m) (he : m * θ < π) :
    sin θ ^ 2 + sin θ * cos θ * cos (m * θ) / sin (m * θ) ≤ 1 / m := by
  have hn := h.sin_mul hm he
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc := diagonal h he.le
  rw [cos_sub] at hc
  field_simp
  linarith

lemma mixed_coef (h : Angle θ) (hm : 2 ≤ m) (he : m * θ < π) :
    1 / m ≤ sin θ * cos θ / sin (m * θ) := by
  have hn := h.sin_mul (show 0 < m by omega) he
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  field_simp
  linarith [mixed h hm he.le]

lemma interval (h : Angle θ) (hm : 0 < m) (he : m * θ < π)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sin θ * cos θ * ((cos (m * θ) * (a^2+b^2) - 2*a*b) / sin (m * θ)) ≤
    (a-b)^2 / m - sin θ ^ 2 * quota m a b := by
  by_cases h1 : m = 1
  · subst m
    simp only [quota, if_true, Nat.cast_one, one_mul, div_one]
    rw [show sin θ * cos θ * ((cos θ * (a^2+b^2) - 2*a*b) / sin θ) =
        cos θ * (cos θ * (a^2+b^2) - 2*a*b) by
          have hs := h.sin
          field_simp]
    have hs := sin_sq_add_cos_sq θ
    have hc := mul_nonneg (mul_nonneg h.cos (sub_nonneg.mpr (cos_le_one θ)))
      (mul_nonneg ha hb)
    linarith [congrArg (fun x => x * (a-b)^2) hs]
  · have hd := mul_le_mul_of_nonneg_right (diag_coef h hm he)
      (add_nonneg (sq_nonneg a) (sq_nonneg b))
    have hc := mul_le_mul_of_nonneg_right (mixed_coef h (show 2 ≤ m by omega) he)
      (mul_nonneg ha hb)
    rw [quota, if_neg h1]
    simp only [div_eq_mul_inv] at hd hc ⊢
    linarith

end
end Cube.Flux
