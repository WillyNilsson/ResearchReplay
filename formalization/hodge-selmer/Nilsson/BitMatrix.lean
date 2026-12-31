module

public import Nilsson.BitCount
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Transfer from self-adjoint operators to symmetric second forms
with a fixed first form in arbitrary split coordinates. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Matrix Module
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem symmetric_iff (D : Matrix ι ι k) :
    D.IsSymm ↔ ∀ x y, x ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ (D *ᵥ x) := by
  refine ⟨fun h _ _ => h.dotProduct_mulVec_comm,fun h => ?_⟩
  apply Matrix.mulVec_injective
  apply funext
  intro x
  apply dotProduct_eq
  intro y
  rw [dotProduct_comm,Matrix.dotProduct_transpose_mulVec,h,dotProduct_comm]

variable (A : Matrix ι ι k) (S : (ι → k) ≃ₗ[k] Split.V k)
    (hs : ∀ x y, x ⬝ᵥ (A *ᵥ y) = Split.pair (S x) (S y))

include hs in
theorem unit : IsUnit A.det := by
  apply isUnit_iff_ne_zero.mpr
  rw [Ne,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨z,hz,h⟩
  apply hz
  apply S.injective
  rw [map_zero]
  apply Split.perfect
  intro x
  obtain ⟨v,rfl⟩ := S.surjective x
  rw [Split.swap,← hs,h,dotProduct_zero]

def coordinates :
    Matrix ι ι k ≃ Operator k :=
  let m : Matrix ι ι k ≃ Matrix ι ι k := {
    toFun D := -A⁻¹ * D
    invFun M := -A * M
    left_inv D := by change -A * (-A⁻¹ * D) = D; rw [neg_mul,neg_mul,mul_neg,neg_neg,mul_nonsing_inv_cancel_left _ _ (unit A S hs)]
    right_inv M := by change -A⁻¹ * (-A * M) = M; rw [neg_mul,neg_mul,mul_neg,neg_neg,nonsing_inv_mul_cancel_left _ _ (unit A S hs)] }
  m.trans (Matrix.toLin'.toEquiv.trans S.conj.toEquiv)

theorem coordinates_act (D : Matrix ι ι k) (x : ι → k) :
    coordinates A S hs D (S x) = S ((-A⁻¹ * D) *ᵥ x) := by
  change S ((-A⁻¹ * D) *ᵥ S.symm (S x)) = _
  rw [S.symm_apply_apply]

theorem coordinates_poly (D : Matrix ι ι k) :
    (coordinates A S hs D).charpoly = (-A⁻¹ * D).charpoly := by
  change (S.conj (-A⁻¹ * D).toLin').charpoly = _
  rw [LinearEquiv.charpoly_conj,Matrix.charpoly_toLin']

theorem coordinates_pair (D : Matrix ι ι k) (x y : ι → k) :
    Split.pair (S x) (coordinates A S hs D (S y)) = -(x ⬝ᵥ (D *ᵥ y)) := by
  rw [coordinates_act,← hs,mulVec_mulVec,neg_mul,mul_neg,
    mul_nonsing_inv_cancel_left _ _ (unit A S hs),neg_mulVec,dotProduct_neg]

theorem coordinates_symmetric (D : Matrix ι ι k) :
    D.IsSymm ↔ symmetric (coordinates A S hs D) := by
  rw [symmetric_iff]
  constructor
  · intro h x y
    obtain ⟨a,rfl⟩ := S.surjective x
    obtain ⟨b,rfl⟩ := S.surjective y
    rw [Split.swap,coordinates_pair,coordinates_pair,h]
  intro h x y
  have he := h (S y) (S x)
  rw [Split.swap,coordinates_pair,coordinates_pair] at he
  exact neg_injective he

end Nilsson.Bit
end
