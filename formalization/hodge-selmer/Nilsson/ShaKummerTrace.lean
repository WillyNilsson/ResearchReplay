module

public import Nilsson.ShaKummerCt
public import Mathlib.RingTheory.Discriminant
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Ring

/-! The quaternary trace pencil in sec:quaternary. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil
open Matrix Algebra Module Polynomial

variable {k B : Type*} [Field k] [Field B] [Algebra k B]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k B)

def twisted (z : B) : Matrix ι ι k :=
  traceMatrix k b * leftMulMatrix b z

theorem twisted_apply (z : B) (i j : ι) :
    twisted b z i j = Algebra.trace k B (z * b i * b j) := by
  have he := congrFun (traceMatrix_of_basis_mulVec b (z * b j)) i
  simp only [twisted,Matrix.mul_apply,leftMulMatrix_eq_repr_mul]
  rw [mul_right_comm]
  exact he

theorem symmetric (z : B) : (twisted b z).IsSymm := by
  apply Matrix.ext
  intro i j
  rw [transpose_apply,twisted_apply,twisted_apply,mul_right_comm]

theorem twisted_det (z : B) :
    (twisted b z).det = discr k b * norm k z := by
  rw [twisted,det_mul,discr_def,norm_eq_matrix_det b]

variable (p : PowerBasis k B)

def deriv : B := aeval p.gen (minpoly k p.gen).derivative

def first (α : B) := twisted p.basis (α / deriv p)

def second (α : B) := -twisted p.basis ((α / deriv p) * p.gen)

theorem entries (α : B) (i j : Fin p.dim) :
    first p α i j = Algebra.trace k B (α * p.basis i * p.basis j / deriv p) ∧
    second p α i j = -Algebra.trace k B
      (α * (p.gen * p.basis i) * p.basis j / deriv p) := by
  rw [first,second,Matrix.neg_apply,twisted_apply,twisted_apply]
  constructor
  · congr 1
    ring
  congr 2
  ring

theorem relation (α : B) :
    second p α = -(first p α * leftMulMatrix p.basis p.gen) := by
  rw [first,second,twisted,twisted,map_mul,Matrix.mul_assoc]

variable [FiniteDimensional k B] [Algebra.IsSeparable k B]

theorem determinant (four : finrank k B = 4) (α : B) :
    (first p α).det = norm k α := by
  have hd : discr k p.basis = norm k (deriv p) := by
    rw [discr_powerBasis_eq_norm,four,show (4 : ℕ) * (4 - 1) / 2 = 6 by decide,
      show (-1 : k) ^ 6 = 1 by ring,one_mul]
    rfl
  have hn := discr_not_zero_of_basis k p.basis
  rw [hd,norm_ne_zero_iff] at hn
  rw [first,twisted_det,hd,← map_mul,mul_div_cancel₀ _ hn]

theorem quaternary (four : finrank k B = 4) (α : B) (ne : α ≠ 0)
    (sq : IsSquare (norm k α)) :
    (first p α).IsSymm ∧ (second p α).IsSymm ∧
      IsUnit (first p α).det ∧ IsSquare (first p α).det ∧
      (-(first p α)⁻¹ * second p α).charpoly = minpoly k p.gen := by
  have hu : IsUnit (first p α).det := by
    rw [determinant p four]
    exact IsUnit.mk0 _ (norm_ne_zero_iff.mpr ne)
  refine ⟨symmetric _ _,(symmetric _ _).neg,hu,(determinant p four α).symm ▸ sq,?_⟩
  rw [relation,neg_mul_neg,nonsing_inv_mul_cancel_left _ _ hu,charpoly_leftMulMatrix]

end Nilsson.ShaBase.Pencil
end
