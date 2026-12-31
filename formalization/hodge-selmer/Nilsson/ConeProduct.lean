module

public import Nilsson.ConeFourier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-! Product conductor gain on the squarefree factor.
The conductor is the product of field orders at nontrivial components. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical

variable {J : Type*} [Fintype J] {k : J → Type*} [∀ j, Field (k j)] [∀ j, Fintype (k j)]
  (ψ : ∀ j, AddChar (Bit.Upper → k j) ℂ)

def modulus (k : J → Type*) [∀ j, Fintype (k j)] := ∏ j, Fintype.card (k j)

def factor {K : Type*} [Field K] [Fintype K] (χ : AddChar (Bit.Upper → K) ℂ) :=
  if χ = 1 then 1 else Fintype.card K

def conductor := ∏ j, factor (ψ j)

def productSum := ∑ x : ∀ j, Ten (k j), ∏ j, ψ j (x j).val

theorem product_eq : productSum ψ = ∏ j, coefficient (ψ j) :=
  (Fintype.prod_sum (fun j (x : Ten (k j)) => ψ j x.val)).symm

theorem factor_bound {K : Type*} [Field K] [Fintype K] (χ : AddChar (Bit.Upper → K) ℂ)
    (odd : (2 : K) ≠ 0) : (factor χ : ℝ) * ‖coefficient χ‖ ≤ (Fintype.card K : ℝ)^4 := by
  unfold factor
  split
  next h => rw [h,zero_frequency,norm_pow,Complex.norm_natCast,Nat.cast_one,one_mul]
  next h =>
    have he := quaternary_bound χ odd h
    rw [zero_frequency,norm_pow,Complex.norm_natCast] at he
    exact he

theorem product_bound (odd : ∀ j, (2 : k j) ≠ 0) :
    (conductor ψ : ℝ) * ‖productSum ψ‖ ≤ (modulus k : ℝ)^4 := by
  rw [conductor,modulus,product_eq,norm_prod,Nat.cast_prod,Nat.cast_prod,
    ← prod_mul_distrib,← prod_pow]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => factor_bound (ψ j) (odd j))

theorem zero_product (k : J → Type*) [∀ j, Field (k j)] [∀ j, Fintype (k j)] :
    productSum (fun j => (1 : AddChar (Bit.Upper → k j) ℂ)) = (modulus k : ℂ)^4 := by
  simp only [product_eq,zero_frequency,modulus,Nat.cast_prod,prod_pow]

end Nilsson.Cone
end
