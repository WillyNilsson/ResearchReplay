module

public import Nilsson.ConeMixed
import Mathlib.Algebra.BigOperators.Pi

/-! Any additive character on the full product of coefficient spaces
factors into local characters. No independence input is required. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical

variable {J P : Type*} [Fintype J] [Fintype P]
  {k : J → Type*} [∀ j, Field (k j)]
  {l : P → Type*} [∀ p, Field (l p)]

abbrev Coeffs (k : J → Type*) := ∀ j, Bit.Upper → k j

def component (ψ : AddChar (Coeffs k) ℂ) (j : J) : AddChar (Bit.Upper → k j) ℂ where
  toFun x := ψ (Pi.single j x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [Pi.single_add,ψ.map_add_eq_mul]

theorem decompose (ψ : AddChar (Coeffs k) ℂ) (x : Coeffs k) :
    ψ x = ∏ j, component ψ j (x j) := by
  have he (s : Finset J) :
      ψ (∑ j ∈ s, Pi.single j (x j)) = ∏ j ∈ s, component ψ j (x j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj,ψ.map_add_eq_mul,ih,prod_insert hj]
      rfl
  simpa only [univ_sum_single] using he univ

variable (χ : AddChar (Coeffs k × Coeffs l) ℂ)

def onModulus : AddChar (Coeffs k) ℂ where
  toFun x := χ (x,0)
  map_zero_eq_one' := χ.map_zero_eq_one
  map_add_eq_mul' x y := by
    have := χ.map_add_eq_mul (x,0) (y,0)
    simpa using this

def onFixed : AddChar (Coeffs l) ℂ where
  toFun x := χ (0,x)
  map_zero_eq_one' := χ.map_zero_eq_one
  map_add_eq_mul' x y := by
    have := χ.map_add_eq_mul (0,x) (0,y)
    simpa using this

theorem restrict_pair (x : Coeffs k) (y : Coeffs l) :
    χ (x,y) = (∏ j, component (onModulus χ) j (x j)) *
      ∏ p, component (onFixed χ) p (y p) := by
  rw [← decompose,← decompose]
  have he := χ.map_add_eq_mul (x,0) (0,y)
  simpa [onModulus,onFixed] using he

variable [∀ j, Fintype (k j)] [∀ p, Fintype (l p)]
  (A : ∀ p, Bit.FourMat (l p))

def normalized :=
  (∑ x : ∀ j, Ten (k j), ∑ y : Chosen A, χ (fun j => (x j).val,fun p => upper (y p).val)) /
    ((modulus k : ℂ)^10 * (modulus l : ℂ)^10)

theorem normalized_eq :
    normalized χ A = mixed (component (onModulus χ)) A (component (onFixed χ)) := by
  simp only [normalized,mixed,productSum,fixedSum,restrict_pair,← mul_sum,← sum_mul]

theorem conductor_bound (odd : ∀ j, (2 : k j) ≠ 0) :
    (conductor (component (onModulus χ)) : ℝ) * (modulus k : ℝ)^6 * ‖normalized χ A‖ ≤
      (Bit.matrixMass A : ℝ) := by
  rw [normalized_eq]
  exact mixed_bound _ _ _ odd

theorem normalized_zero (k : J → Type*) [∀ j, Field (k j)] [∀ j, Fintype (k j)] :
    ‖normalized (1 : AddChar (Coeffs k × Coeffs l) ℂ) A‖ =
      (Bit.matrixMass A : ℝ) / (modulus k : ℝ)^6 := by
  rw [normalized_eq]
  exact mixed_zero A k

end Nilsson.Cone
end
