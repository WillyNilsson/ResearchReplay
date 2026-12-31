module

public import Nilsson.RecognitionRepresentation
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Nilsson.KugaPolarize

/-! Pairwise and fourfold tensor basis coordinates with the exact
action of the word matrices. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix
open scoped TensorProduct

variable {K I W : Type*} [Field K] [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module K W] (b : Basis I K W) (u v : W ≃ₗ[K] W)

local notation "Aut" => (W ≃ₗ[K] W)
local notation "WW" => W ⊗[K] W

variable {J : Type*} [Fintype J] [DecidableEq J] (e : J ≃ I × I)

def doubled : Basis J K (W ⊗[K] W) := (b.tensorProduct b).reindex e.symm

theorem doubled_matrix (i j : J) :
    mat (doubled b e) (TensorProduct.congr u u) i j =
      mat b u (e i).1 (e j).1 * mat b u (e i).2 (e j).2 := by
  rw [mat,LinearMap.toMatrix_apply,doubled,Basis.reindex_apply,Basis.repr_reindex_apply]
  change ((b.tensorProduct b).repr (TensorProduct.congr u u
    ((b.tensorProduct b) ((e j).1,(e j).2)))) ((e i).1,(e i).2) = _
  rw [Basis.tensorProduct_apply,TensorProduct.congr_tmul,Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul,mul_comm]
  simp only [mat,LinearMap.toMatrix_apply,LinearEquiv.coe_coe]

def pairBasis : Basis (Word I 2) K (W ⊗[K] W) := doubled b (finTwoArrowEquiv I)

theorem pair_matrix : mat (pairBasis b) (TensorProduct.congr u u) = power (mat b u) 2 := by
  ext i j
  rw [pairBasis,doubled_matrix,power_apply,Fin.prod_univ_two]
  rfl

def fourBasis : Basis (Word I 4) K (WW ⊗[K] WW) :=
  doubled (pairBasis b) (Fin.appendEquiv 2 2).symm

theorem four_matrix : mat (fourBasis b) (Kuga.diagonal u) = power (mat b u) 4 := by
  ext i j
  obtain ⟨⟨a,c⟩,rfl⟩ := (Fin.appendEquiv 2 2).surjective i
  obtain ⟨⟨b',d⟩,rfl⟩ := (Fin.appendEquiv 2 2).surjective j
  rw [fourBasis,Kuga.diagonal,doubled_matrix,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    pair_matrix]
  exact (entry_append (mat b u) a b' c d).symm

theorem invariant_iff (z : W) : mat b u *ᵥ b.equivFun z = b.equivFun z ↔ u z = z := by
  rw [show mat b u *ᵥ b.equivFun z = b.equivFun (u z) from
    LinearMap.toMatrix_mulVec_repr b b u.toLinearMap z]
  exact b.equivFun.injective.eq_iff

theorem pair_iff (z : WW) :
    power (mat b u) 2 *ᵥ (pairBasis b).equivFun z = (pairBasis b).equivFun z ↔
      TensorProduct.congr u u z = z := by
  rw [← pair_matrix,invariant_iff]

theorem four_iff (z : WW ⊗[K] WW) :
    power (mat b u) 4 *ᵥ (fourBasis b).equivFun z = (fourBasis b).equivFun z ↔
      Kuga.diagonal u z = z := by
  rw [← four_matrix,invariant_iff]

end Nilsson.Recognition

