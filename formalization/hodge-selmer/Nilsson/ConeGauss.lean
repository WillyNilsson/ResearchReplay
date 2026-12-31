module

public import Nilsson.ConePolar
import Mathlib.Tactic.Abel

/-! Quadratic autocorrelation over the vector space, computed exactly
using a translation in each nontrivial polar direction. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical ComplexConjugate

variable {k ι : Type*} [Field k] [Fintype k] [Fintype ι]
  (χ : AddChar (Matrix ι ι k) ℂ)

def quadratic (x : ι → k) := χ (vecMulVec x x)

def gauss := ∑ x, quadratic χ x

theorem difference (x y : ι → k) :
    quadratic χ (x+y) * conj (quadratic χ y) = quadratic χ x * χ (polar x y) := by
  rw [quadratic,quadratic,quadratic,← χ.map_neg_eq_conj,← χ.map_add_eq_mul,
    ← χ.map_add_eq_mul]
  apply congrArg χ
  rw [polar,add_vecMulVec,vecMulVec_add,vecMulVec_add]
  abel

theorem polar_sum (x : ι → k) (hx : x ∉ radical χ) :
    ∑ y, χ (polar x y) = 0 := by
  change ¬∀ y, χ (polar x y) = 1 at hx
  obtain ⟨z,hz⟩ := not_forall.mp hx
  have he := Equiv.sum_comp (Equiv.addRight z) (fun y => χ (polar x y))
  have hs (y : ι → k) : polar x (y+z) = polar x y + polar x z := by
    rw [polar,vecMulVec_add,add_vecMulVec,add_add_add_comm]
    rfl
  simp only [Equiv.coe_addRight,hs,χ.map_add_eq_mul,← sum_mul] at he
  by_contra hn
  exact hz (mul_left_cancel₀ hn (he.trans (mul_one _).symm))

theorem correlation (odd : (2 : k) ≠ 0) (x : ι → k) :
    ∑ y, quadratic χ (x+y) * conj (quadratic χ y) =
      if x ∈ radical χ then (Fintype.card (ι → k) : ℂ) else 0 := by
  simp only [difference,← mul_sum]
  split
  next hx =>
    have h : ∀ y, χ (polar x y) = 1 := hx
    simp [h,quadratic,trivial_on_radical χ odd _ hx]
  next hx => rw [polar_sum χ x hx,mul_zero]

theorem norm_identity (odd : (2 : k) ≠ 0) :
    ‖gauss χ‖ ^ 2 = (Nat.card (radical χ) : ℝ) * (Fintype.card (ι → k) : ℝ) := by
  have h (y : ι → k) :
      ∑ x, quadratic χ (x+y) * conj (quadratic χ y) = gauss χ * conj (quadratic χ y) := by
    rw [← sum_mul]
    exact congrArg (· * conj (quadratic χ y)) (Equiv.sum_comp (Equiv.addRight y) (quadratic χ))
  have he := sum_congr (show (univ : Finset (ι → k)) = univ from rfl) (fun x _ => correlation χ odd x)
  rw [sum_comm] at he
  simp only [h,← mul_sum,← map_sum] at he
  change gauss χ * conj (gauss χ) = _ at he
  rw [Complex.mul_conj',← sum_filter,sum_const, nsmul_eq_mul] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact he

end Nilsson.Cone
end
