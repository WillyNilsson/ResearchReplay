module

public import Nilsson.KugaPolarize

/-! Fixing the inverse polarization among the two-slot tensors forces
preservation of the pairing. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open Module LinearMap
open scoped TensorProduct

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
local notation "E" => End K W
variable (D : W ≃ₗ[K] Dual K W) (u : W ≃ₗ[K] W)
local notation "WW" => W ⊗[K] W

omit [FiniteDimensional K W] in
theorem flip_inj : Function.Injective D.toLinearMap.flip := by
  intro x y he
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro d
  obtain ⟨z,rfl⟩ := D.surjective d
  rw [map_sub,sub_eq_zero]
  exact LinearMap.congr_fun he z

def flipped : W ≃ₗ[K] Dual K W :=
  LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap.flip (flip_inj D) Subspace.dual_finrank_eq.symm

def adjoint : W ≃ₗ[K] W :=
  ((flipped D).trans u.dualMap).trans (flipped D).symm

theorem adjoint_eq (x y : W) : D x (adjoint D u y) = D (u x) y :=
  LinearMap.congr_fun ((flipped D).apply_symm_apply (u.dualMap (flipped D y))) x

theorem two_transport (X : WW) (z : W) :
    two D (TensorProduct.congr u u X) z = u (two D X (adjoint D u z)) := by
  induction X using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.congr_tmul,two_apply,two_apply,adjoint_eq,map_smul]
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,hx,hy]

def coform : WW := (two D).symm 1

theorem coform_iff :
    TensorProduct.congr u u (coform D) = coform D ↔ ∀ x y, D (u x) (u y) = D x y := by
  have he : two D (coform D) = 1 := (two D).apply_symm_apply _
  constructor
  · intro h x y
    have hh := two_transport D u (coform D) (u y)
    rw [h,he] at hh
    have hi : y = adjoint D u (u y) := u.injective hh
    rw [← adjoint_eq,← hi]
  · intro h
    apply (two D).injective
    rw [two_conj D u h,he]
    exact map_one (u.conjAlgEquiv K)

end Nilsson.Kuga
