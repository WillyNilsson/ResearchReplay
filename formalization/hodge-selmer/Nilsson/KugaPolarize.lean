module

public import Nilsson.KugaTraceDual

/-! Explicitly passing to four degree-one factors with a perfect
bilinear pairing. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open Module LinearMap
open scoped TensorProduct

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
local notation "E" => End K W
variable (D : W ≃ₗ[K] Dual K W) (u : W ≃ₗ[K] W)
local notation "WW" => W ⊗[K] W

def two : WW ≃ₗ[K] E :=
  (TensorProduct.congr D (LinearEquiv.refl K W)).trans (dualTensorHomEquiv K W W)

theorem two_apply (x y z : W) : two D (x ⊗ₜ[K] y) z = D x z • y := rfl

theorem two_conj (h : ∀ x y, D (u x) (u y) = D x y) (X : WW) :
    two D (TensorProduct.congr u u X) = u.conj (two D X) := by
  induction X using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,← map_add,← map_add]
  | tmul x y =>
    ext z
    obtain ⟨z,rfl⟩ := u.surjective z
    rw [TensorProduct.congr_tmul,LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply,two_apply,two_apply,h,map_smul]

def four : WW ⊗[K] WW ≃ₗ[K] E ⊗[K] E := TensorProduct.congr (two D) (two D)

def diagonal : WW ⊗[K] WW ≃ₗ[K] WW ⊗[K] WW :=
  TensorProduct.congr (TensorProduct.congr u u) (TensorProduct.congr u u)

theorem four_conj (h : ∀ x y, D (u x) (u y) = D x y) (X : WW ⊗[K] WW) :
    four D (diagonal u X) = TensorProduct.congr u.conj u.conj (four D X) := by
  induction X using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,← map_add,← map_add]
  | tmul x y =>
    unfold diagonal four
    rw [TensorProduct.congr_tmul,TensorProduct.congr_tmul,TensorProduct.congr_tmul,
      TensorProduct.congr_tmul,two_conj D u h,two_conj D u h]

theorem four_fix (h : ∀ x y, D (u x) (u y) = D x y) (X : E ⊗[K] E) :
    diagonal u ((four D).symm X) = (four D).symm X ↔
      TensorProduct.congr u.conj u.conj X = X := by
  rw [← (four D).injective.eq_iff,four_conj D u h,LinearEquiv.apply_symm_apply]

end Nilsson.Kuga
