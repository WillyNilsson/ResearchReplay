import Cube.Compare

/-! Discrete completion of squares at the partial sums of the multiplicities. -/

namespace Cube.Flux

open Real
noncomputable section

variable {θ a b u v : ℝ} {m : ℕ}

lemma cot_bound (hu : 0 ≤ u) (hv : v ≤ π) (hw : u < v)
    (hz : u = 0 → a = 0) (hp : v = π → b = 0) :
    cot v * b^2 - cot u * a^2 ≤
      (cos (v-u) * (a^2+b^2) - 2*a*b) / sin (v-u) := by
  by_cases hu0 : u = 0
  · rw [hz hu0, hu0]
    simp only [cot_eq_cos_div_sin, sub_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, zero_mul, zero_add]
    exact le_of_eq (by ring)
  by_cases hvp : v = π
  · rw [hp hvp, hvp, sin_pi_sub, cos_pi_sub]
    simp only [cot_eq_cos_div_sin, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, add_zero, sub_zero]
    exact le_of_eq (by ring)
  have hu' := lt_of_le_of_ne hu (Ne.symm hu0)
  have hv' := lt_of_le_of_ne hv hvp
  have su := sin_pos_of_pos_of_lt_pi hu' (hw.trans hv')
  have sv := sin_pos_of_pos_of_lt_pi (hu'.trans hw) hv'
  have sw := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hw) (show v-u < π by linarith)
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin]
  field_simp
  rw [sin_sub, cos_sub]
  have h₁ := congrArg (fun x => x * (sin v * a)^2) (sin_sq_add_cos_sq u)
  have h₂ := congrArg (fun x => x * (sin u * b)^2) (sin_sq_add_cos_sq v)
  linarith [sq_nonneg (sin v * a - sin u * b)]

def boundary (θ t x : ℝ) : ℝ := sin θ * cos θ * (cot t * x^2)

lemma segment (h : Angle θ) (hm : 0 < m) (he : m * θ < π)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : u + m * θ ≤ π)
    (hz : u = 0 → a = 0) (hp : u + m * θ = π → b = 0) :
    boundary θ (u + m * θ) b - boundary θ u a ≤
    (a-b)^2 / m - sin θ ^ 2 * quota m a b := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : u < u + m * θ := lt_add_of_pos_right _ (mul_pos hm' h.1)
  have hc := cot_bound hu hv hw hz hp
  rw [add_sub_cancel_left] at hc
  rw [boundary, boundary, ← mul_sub]
  exact (mul_le_mul_of_nonneg_left hc (mul_nonneg h.sin.le h.cos)).trans
    (interval h hm he ha hb)

end
end Cube.Flux
