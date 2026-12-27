import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
Finite uniform expectations. We use four phases, without any torus transference.
-/
namespace Oscillation
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

def mean (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

@[simp] lemma mean_const [Nonempty α] (c : ℝ) :
    mean (fun _ : α ↦ c) = c := by
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  field_simp

lemma mean_add (f g : α → ℝ) :
    mean (fun a ↦ f a + g a) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

lemma mean_sub (f g : α → ℝ) :
    mean (fun a ↦ f a - g a) = mean f - mean g := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]

lemma mean_const_mul (r : ℝ) (f : α → ℝ) :
    mean (fun a ↦ r * f a) = r * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

lemma mean_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ h a) (by positivity)

lemma mean_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ mean f :=
  div_nonneg (Finset.sum_nonneg fun a _ ↦ h a) (by positivity)

lemma mean_prod [DecidableEq α] (f : α → β → ℝ) :
    mean (fun w : α → β ↦ ∏ i, f i (w i)) = ∏ i, mean (f i) := by
  simp only [mean, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow, Fintype.prod_sum]

lemma mean_congr {f g : α → ℝ} (h : ∀ a, f a = g a) : mean f = mean g :=
  congrArg mean (funext h)

end
end Oscillation

