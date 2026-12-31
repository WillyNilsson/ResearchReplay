module

public import Nilsson.BinarySpectrum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Character-sum estimates for arbitrary joint laws on finite binary
spaces. No independence of coordinates, or injectivity of the sampling
map into the space of perturbations, is required. -/
@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Binary
open Module Finset
open scoped Classical

variable {B : Type*} [AddCommGroup B] [Module F B] [Fintype B] [Fintype (Dual F B)]

theorem energy_nonnegative (w : B → ℝ) : 0 ≤ energy w := by
  apply sum_nonneg
  intro l _
  split
  · exact le_rfl
  exact sq_nonneg _

omit [AddCommGroup B] [Module F B] [Fintype (Dual F B)] in
theorem mass_centered (w : B → ℝ) (P : B → Prop) :
    mass w P = (Nat.card {x // P x} : ℝ) / Fintype.card B * (∑ x, w x) +
      mass (center w) P := by
  have he : (Nat.card {x // P x} : ℝ) / Fintype.card B * (∑ x, w x) =
      ∑ x, if P x then (∑ x, w x) / Fintype.card B else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    ring
  unfold mass
  rw [he,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split <;> simp [center]

theorem mass_square (w : B → ℝ) (P : B → Prop) :
    (mass (center w) P)^2 ≤ (Nat.card {x // P x} : ℝ) / Fintype.card B * energy w := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => if P x then (1:ℝ) else 0) (center w)
  have hc : (∑ x, (if P x then (1:ℝ) else 0)^2) = Nat.card {x // P x} := by
    simp only [ite_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,← sum_filter,sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,
      Fintype.card_subtype,mul_one]
  rw [hc] at h
  have hn : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [energy_formula,← mul_assoc,div_mul_cancel₀ _ hn]
  simpa only [mass,ite_mul,one_mul,zero_mul] using h

/-- A rank cost involves the square root of the squared nontrivial
biases times the uniform failure bound. -/
theorem mass_bound (w : B → ℝ) (pos : ∀ x, 0 ≤ w x) (P : B → Prop) (δ : ℝ)
    (hδ : (Nat.card {x // P x} : ℝ) / Fintype.card B ≤ δ) :
    mass w P ≤ δ * (∑ x, w x) + Real.sqrt (δ * energy w) := by
  rw [mass_centered]
  apply add_le_add (mul_le_mul_of_nonneg_right hδ (sum_nonneg fun x _ => pos x))
  apply Real.le_sqrt_of_sq_le
  exact (mass_square w P).trans (mul_le_mul_of_nonneg_right hδ (energy_nonnegative w))

variable {Ω : Type*} [Fintype Ω] (f : Ω → B) (w : Ω → ℝ)

def push (u : B) : ℝ := ∑ x, if f x = u then w x else 0

omit [AddCommGroup B] [Module F B] [Fintype B] [Fintype (Dual F B)] in
lemma push_nonnegative (pos : ∀ x, 0 ≤ w x) (u : B) : 0 ≤ push f w u := by
  apply sum_nonneg
  intro x _
  split <;> first | exact pos x | exact le_rfl

omit [AddCommGroup B] [Module F B] [Fintype (Dual F B)] in
theorem push_sum (g : B → ℝ) : (∑ u, push f w u * g u) = ∑ x, w x * g (f x) := by
  unfold push
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [AddCommGroup B] [Module F B] [Fintype (Dual F B)] in
theorem push_total : (∑ u, push f w u) = ∑ x, w x := by
  simpa using push_sum f w (fun _ => 1)

omit [AddCommGroup B] [Module F B] [Fintype (Dual F B)] in
theorem push_mass (P : B → Prop) : mass (push f w) P = mass w (fun x => P (f x)) := by
  simpa only [mass,mul_ite,mul_one,mul_zero] using push_sum f w (fun u => if P u then 1 else 0)

def cost (d : ℕ) := Real.sqrt ((1/2:ℝ)^d *
  ∑ l : Dual F B, if l = 0 then 0 else (∑ x, w x * sign (l (f x)))^2)

theorem push_energy (d : ℕ) :
    Real.sqrt ((1/2:ℝ)^d * energy (push f w)) = cost f w d := by
  unfold cost energy bias
  simp_rw [push_sum]

theorem weighted_event (pos : ∀ x, 0 ≤ w x) (P : B → Prop) (d : ℕ)
    (hb : Nat.card {x // P x} * 2^d ≤ Nat.card B) :
    mass w (fun x => P (f x)) ≤ (1/2:ℝ)^d * (∑ x, w x) + cost f w d := by
  have hδ : (Nat.card {x // P x} : ℝ) / Fintype.card B ≤ (1/2:ℝ)^d := by
    rw [div_pow,one_pow,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity),one_mul]
    rw [Nat.card_eq_fintype_card (α := B)] at hb
    exact_mod_cast hb
  have h := mass_bound _ (push_nonnegative f w pos) P _ hδ
  rwa [push_mass,push_total,push_energy] at h

end Nilsson.Sampling.Binary
