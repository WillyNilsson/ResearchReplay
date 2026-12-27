import Cube.Imports
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Elementary comparisons at equally spaced angles used in the cross-ratio estimate. -/

namespace Cube.Flux

open Real
noncomputable section

def Angle (θ : ℝ) : Prop := 0 < θ ∧ θ ≤ π / 2

variable {θ : ℝ} {m : ℕ}

lemma Angle.cos (h : Angle θ) : 0 ≤ Real.cos θ :=
  cos_nonneg_of_mem_Icc ⟨by linarith [h.1, pi_pos], h.2⟩

lemma Angle.sin (h : Angle θ) : 0 < Real.sin θ :=
  sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos])

lemma Angle.sin_mul (h : Angle θ) (hm : 0 < m) (he : m * θ < π) :
    0 < Real.sin (m * θ) :=
  sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast hm) h.1) he

lemma diagonal (h : Angle θ) (he : m * θ ≤ π) :
    m * sin θ * cos (m * θ - θ) ≤ sin (m * θ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at he ⊢
    rw [add_mul _ _ θ, one_mul] at he ⊢
    rw [add_sub_cancel_right, sin_add]
    have hm : m * θ ≤ π := by linarith [h.1]
    have hb : (m : ℝ) * sin θ * cos (m * θ) ≤ sin (m * θ) * cos θ := by
      by_cases hz : m = 0
      · subst m
        simp
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hm) h.cos)
      rw [mul_assoc ((m : ℝ) * sin θ)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) h.sin.le)
      have hl : θ ≤ m * θ := le_mul_of_one_le_left h.1.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
      have hd := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hl)
        (show (m : ℝ) * θ - θ ≤ π by linarith [h.1])
      have hc := cos_add (m * θ - θ) θ
      rw [sub_add_cancel] at hc
      linarith [mul_nonneg hd h.sin.le]
    linarith

lemma mixed (h : Angle θ) (hm : 2 ≤ m) (he : m * θ ≤ π) :
    sin (m * θ) ≤ m * (sin θ * cos θ) := by
  induction m, hm using Nat.le_induction with
  | base => simp [sin_two_mul, mul_assoc]
  | succ m hm ih =>
    push_cast at he ⊢
    rw [add_mul, one_mul] at he ⊢
    rw [sin_add]
    have hθ : m * θ ≤ π := by linarith [h.1]
    have h₀ : θ ≤ m * θ :=
      le_mul_of_one_le_left h.1.le (by exact_mod_cast (show 1 ≤ m by omega))
    have hc := cos_le_cos_of_nonneg_of_le_pi h.1.le hθ h₀
    have hs := sin_nonneg_of_nonneg_of_le_pi (h.1.le.trans h₀) hθ
    linarith [ih hθ, mul_le_mul_of_nonneg_right hc h.sin.le,
      mul_le_mul_of_nonneg_left (cos_le_one θ) hs]

end
end Cube.Flux
