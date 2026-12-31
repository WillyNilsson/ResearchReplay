module

public import Nilsson.ConeProduct
public import Nilsson.ShortProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Combine the conductor gain and the fixed-place square tests.
Normalize by all ten entries at every place. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical

variable {J P : Type*} [Fintype J] [Fintype P]
  {k : J → Type*} [∀ j, Field (k j)] [∀ j, Fintype (k j)]
  {l : P → Type*} [∀ p, Field (l p)] [∀ p, Fintype (l p)]
  (ψ : ∀ j, AddChar (Bit.Upper → k j) ℂ)
  (A : ∀ p, Bit.FourMat (l p))
  (φ : ∀ p, AddChar (Bit.Upper → l p) ℂ)

abbrev Chosen := ∀ p, {D // Bit.matrixTest (A p) D}

def fixedSum := ∑ x : Chosen A, ∏ p, φ p (upper (x p).val)

theorem fixed_bound : ‖fixedSum A φ‖ ≤ (Nat.card (Chosen A) : ℝ) := by
  apply (norm_sum_le _ _).trans
  simp [norm_prod,AddChar.norm_apply,Nat.card_eq_fintype_card]

def mixed := productSum ψ * fixedSum A φ / ((modulus k : ℂ)^10 * (modulus l : ℂ)^10)

theorem modulus_pos (k : J → Type*) [∀ j, Field (k j)] [∀ j, Fintype (k j)] :
    0 < modulus k := prod_pos fun _ _ => Fintype.card_pos

theorem fixed_mass :
    (Bit.matrixMass A : ℝ) = (Nat.card (Chosen A) : ℝ) / (modulus l : ℝ)^10 := by
  have he : Nat.card (∀ p, {D : Bit.FourMat (l p) // D.IsSymm}) = (modulus l)^10 := by
    rw [Nat.card_pi,modulus,← prod_pow]
    apply prod_congr rfl
    intro p _
    rw [Bit.symmetric_count,Nat.card_eq_fintype_card]
  rw [Bit.matrixMass,he]
  simp [Chosen]

theorem mixed_bound (odd : ∀ j, (2 : k j) ≠ 0) :
    (conductor ψ : ℝ) * (modulus k : ℝ)^6 * ‖mixed ψ A φ‖ ≤ (Bit.matrixMass A : ℝ) := by
  rw [fixed_mass,mixed,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,
    Complex.norm_natCast,Complex.norm_natCast]
  have hk : 0 < (modulus k : ℝ) := by exact_mod_cast modulus_pos k
  have hl : 0 < (modulus l : ℝ) := by exact_mod_cast modulus_pos l
  have he := mul_le_mul (product_bound ψ odd) (fixed_bound A φ) (norm_nonneg _) (by positivity)
  field_simp
  exact he

theorem mixed_zero (k : J → Type*) [∀ j, Field (k j)] [∀ j, Fintype (k j)] :
    ‖mixed (fun j => (1 : AddChar (Bit.Upper → k j) ℂ)) A (fun _ => 1)‖ =
      (Bit.matrixMass A : ℝ) / (modulus k : ℝ)^6 := by
  have hz : fixedSum A (fun _ => 1) = (Nat.card (Chosen A) : ℂ) := by
    simp [fixedSum,Nat.card_eq_fintype_card]
  rw [fixed_mass,mixed,zero_product,hz,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_pow,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast]
  have hk : 0 < (modulus k : ℝ) := by exact_mod_cast modulus_pos k
  have hl : 0 < (modulus l : ℝ) := by exact_mod_cast modulus_pos l
  field_simp

end Nilsson.Cone
end
