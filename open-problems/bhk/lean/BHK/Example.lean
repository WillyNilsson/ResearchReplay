import BHK.Covariance
import Mathlib.Tactic.NormNum

noncomputable section
namespace BHK
open E

def uniform (p : ℝ) : E → ℝ := fun _ => p

theorem uniform_formula (p : ℝ) (h : 0 < mass (uniform p) Q) :
    covariance (uniform p) left right =
    p^3 * (1-p)^2 * (1 - 2*p^2 + p^5) / (mass (uniform p) Q)^2 := by
  rw [general_formula _ h]
  unfold uniform
  ring

theorem uniform_Q (p : ℝ) :
    mass (uniform p) Q = (1-p)^2 + 2*p*(1-p)*(1-p^3) + p^2*(1-p) := by
  rw [mass_Q]
  simp only [table_eq, face, avoid, uniform, if_true, Bool.false_eq_true, if_false]
  ring

theorem uniform_Q_pos {p : ℝ} (h : 0 ≤ p) (h' : p < 1) :
    0 < mass (uniform p) Q := by
  rw [uniform_Q]
  have hs : 0 < 1-p := sub_pos.mpr h'
  have hu : 0 < 1 - p^3 := by
    have := mul_pos hs (show 0 < 1 + p + p^2 by positivity)
    linarith
  positivity

theorem strict_iff {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    covariance (uniform p) left right < 0 ↔
      0 < p^4 + p^3 + p^2 - p - 1 := by
  have hz := uniform_Q_pos hp.le h1
  have h : 0 < 1-p := sub_pos.mpr h1
  rw [uniform_formula _ hz, div_lt_iff₀ (by positivity), zero_mul]
  have he : p^3 * (1-p)^2 * (1 - 2*p^2 + p^5) =
      -(p^3 * (1-p)^3 * (p^4 + p^3 + p^2 - p - 1)) := by ring
  rw [he, neg_neg_iff_pos, mul_pos_iff_of_pos_left (by positivity)]

theorem Q_mass_example : mass (uniform (9/10)) Q = 6989/50000 := by
  rw [uniform_Q]
  norm_num

theorem exact_result : covariance (uniform (9/10)) left right = -2151279/195384484 := by
  rw [uniform_formula _ (by rw [Q_mass_example]; norm_num), Q_mass_example]
  norm_num

/-- All conclusions in the published question that are needed to refute the conjecture. -/
theorem counterexample :
    ∃ (p : E → ℝ) (f g : Test), (∀ e, p e = 9/10) ∧ Valid p ∧
      (∀ ω, 0 ≤ weight p ω) ∧ (∑ ω, weight p ω) = 1 ∧
      Signed f ∧ Signed g ∧ 0 < mass p Q ∧
      conditional p (fun A B => f A B * g A B) < conditional p f * conditional p g := by
  have hv : Valid (uniform (9/10)) := fun e => by norm_num [uniform]
  refine ⟨uniform (9/10), left, right, fun _ => rfl, hv, weight_nonneg hv,
    normalized _, signed_left, signed_right, ?_, ?_⟩
  · rw [Q_mass_example]
    norm_num
  · apply sub_neg.mp
    change covariance _ _ _ < 0
    rw [exact_result]
    norm_num

end BHK
