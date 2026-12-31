module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Ring

/-! Any nontrivial frequency on the symmetric matrices gives a proper
polar radical in odd characteristic. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module
open scoped Classical

variable {k ι : Type*} [Field k]
  (χ : AddChar (Matrix ι ι k) ℂ)

def Frequency := ∃ A : Matrix ι ι k, A.IsSymm ∧ χ A ≠ 1

def polar (x y : ι → k) := vecMulVec x y + vecMulVec y x

theorem polar_add (x y z : ι → k) : polar (x+y) z = polar x z + polar y z := by
  rw [polar,add_vecMulVec,vecMulVec_add,add_add_add_comm]
  rfl

theorem polar_scale (a : k) (x y : ι → k) : polar (a • x) y = polar x (a • y) := by
  simp only [polar,smul_vecMulVec,vecMulVec_smul]

def radical : Submodule k (ι → k) where
  carrier := {x | ∀ y, χ (polar x y) = 1}
  zero_mem' := by intro y; simp [polar]
  add_mem' := by
    intro x z hx hz y
    rw [polar_add,χ.map_add_eq_mul,hx y,hz y,one_mul]
  smul_mem' := by
    intro a x hx y
    rw [polar_scale,hx]

theorem trivial_on_radical (odd : (2 : k) ≠ 0) (x : ι → k) (hx : x ∈ radical χ) :
    χ (vecMulVec x x) = 1 := by
  have he : polar x ((2 : k)⁻¹ • x) = vecMulVec x x := by
    rw [polar,smul_vecMulVec,vecMulVec_smul,← add_smul,← two_mul,
      mul_inv_cancel₀ odd,one_smul]
  rw [← he]
  exact hx _

variable [Fintype ι]

theorem rows (A : Matrix ι ι k) :
    (∑ i, polar (Pi.single i (1:k)) (A.row i)) = A + Aᵀ := by
  apply Matrix.ext
  intro i j
  simp [Matrix.sum_apply,polar,Pi.single_apply,ite_mul,mul_ite,Matrix.row,vecMulVec_apply,Finset.sum_add_distrib]

theorem proper (odd : (2 : k) ≠ 0) (h : Frequency χ) : radical χ ≠ ⊤ := by
  obtain ⟨A,hs,hn⟩ := h
  intro htop
  let D := (2 : k)⁻¹ • A
  have he : (∑ i, polar (Pi.single i (1:k)) (D.row i)) = A := by
    unfold D
    rw [rows,transpose_smul,hs.eq,← add_smul,← two_mul,mul_inv_cancel₀ odd,one_smul]
  apply hn
  rw [← he]
  suffices ∀ s : Finset ι, χ (∑ i ∈ s, polar (Pi.single i (1:k)) (D.row i)) = 1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hx : Pi.single i (1:k) ∈ radical χ := by rw [htop]; exact Submodule.mem_top
    rw [Finset.sum_insert hi,χ.map_add_eq_mul,hx _,ih,one_mul]

end Nilsson.Cone
end
