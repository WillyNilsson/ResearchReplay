module

public import Nilsson.SplitDiagonal
public import Nilsson.SplitRotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Any four-dimensional symmetric form of nonzero square determinant
over a finite field of odd characteristic is split. -/

@[expose] public section
noncomputable section
namespace Nilsson.Split
open Module Matrix
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

def quartet : (Fin 4 → k) ≃ₗ[k] V k where
  toFun x := ((x 0,x 1),(x 2,x 3))
  invFun x := ![x.1.1,x.1.2,x.2.1,x.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quartet_pair (w x y : Fin 4 → k) :
    x ⬝ᵥ (diagonal w *ᵥ y) =
      diagonalPair (w 0) (w 1) (w 2) (w 3) (quartet x) (quartet y) := by
  have h (z : Fin 4 → k) : quartet z = ((z 0,z 1),(z 2,z 3)) := rfl
  simp only [dotProduct,Fin.sum_univ_four,mulVec_diagonal,diagonalPair,weigh,h]
  ring

theorem classification [Finite k] (odd : (2 : k) ≠ 0) (A : Matrix ι ι k)
    (size : Fintype.card ι = 4) (sym : A.IsSymm) (nz : A.det ≠ 0) (sq : IsSquare A.det) :
    ∃ S : (ι → k) ≃ₗ[k] V k, ∀ x y, x ⬝ᵥ (A *ᵥ y) = pair (S x) (S y) := by
  obtain ⟨b,w,hw⟩ := orthogonal odd A sym 4 size
  have hd := determinant A nz sq 4 size b
  rw [hw,det_diagonal,Fin.prod_univ_four,mul_assoc (w 0 * w 1)] at hd
  obtain ⟨U,hu⟩ := rotated odd _ _ _ _ hd.1 hd.2
  refine ⟨b.equivFun.trans (quartet.trans U.symm),fun x y => ?_⟩
  have he := A.toBilin'.dotProduct_toMatrix_mulVec b (b.equivFun x) (b.equivFun y)
  rw [hw,quartet_pair,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    Matrix.toBilin'_apply'] at he
  rw [← he,← hu]
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

end Nilsson.Split
end
