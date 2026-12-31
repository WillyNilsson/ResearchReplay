module

public import Nilsson.RecognitionFactor
public import Nilsson.ZariskiTensor

/-! Transporting a geometric tensor action to coordinates. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix
open scoped TensorProduct

variable {K I W : Type*} [Field K] [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module K W] (b : Basis I K W) (u v : W ≃ₗ[K] W)

local notation "Aut" => (W ≃ₗ[K] W)

def mat : Matrix I I K := LinearMap.toMatrix b b u.toLinearMap

theorem mat_one : mat b 1 = 1 := LinearMap.toMatrix_id b

theorem mat_mul : mat b (u*v) = mat b u * mat b v :=
  LinearMap.toMatrix_comp b b b u.toLinearMap v.toLinearMap

theorem mat_of_inverse (g a : Matrix I I K) (h : a*g = 1) (h' : g*a = 1) :
    ∃ r : Aut, mat b r = g := by
  let f := Matrix.toLin b b g
  let p := Matrix.toLin b b a
  have e : f.comp p = LinearMap.id := by
    rw [show f.comp p = Matrix.toLin b b (g*a) from (Matrix.toLin_mul b b b g a).symm,
      h',Matrix.toLin_one]
  have e' : p.comp f = LinearMap.id := by
    rw [show p.comp f = Matrix.toLin b b (a*g) from (Matrix.toLin_mul b b b a g).symm,
      h,Matrix.toLin_one]
  exact ⟨LinearEquiv.ofLinearMap f p e e',LinearMap.toMatrix_toLin b b g⟩

def actionOn (n : ℕ) : Tensor K I n ≃ₗ[K] Tensor K I n where
  toFun x := power (mat b u) n *ᵥ x
  invFun x := power (mat b u⁻¹) n *ᵥ x
  left_inv x := by
    dsimp only
    rw [mulVec_mulVec,← power_mul,← mat_mul,inv_mul_cancel,mat_one,power_one,one_mulVec]
  right_inv x := by
    dsimp only
    rw [mulVec_mulVec,← power_mul,← mat_mul,mul_inv_cancel,mat_one,power_one,one_mulVec]
  map_add' _ _ := mulVec_add _ _ _
  map_smul' _ _ := mulVec_smul _ _ _

def representation (n : ℕ) : Aut →* MatrixClosure.GL K (Tensor K I n) where
  toFun u := actionOn b u n
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change power (mat b 1) n *ᵥ x = x
    rw [mat_one,power_one,one_mulVec]
  map_mul' u v := by
    apply LinearEquiv.ext
    intro x
    change power (mat b (u*v)) n *ᵥ x = power (mat b u) n *ᵥ power (mat b v) n *ᵥ x
    rw [mat_mul,power_mul,mulVec_mulVec]

end Nilsson.Recognition

