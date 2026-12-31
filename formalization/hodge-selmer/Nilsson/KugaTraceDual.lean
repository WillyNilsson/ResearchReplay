module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The trace identification of two endomorphism slots with linear
operators on the endomorphism space, equivariant under any conjugation. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open Module LinearMap
open scoped TensorProduct

variable (K W : Type*) [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
local notation "E" => End K W

def trPair : E →ₗ[K] Dual K E := (LinearMap.mul K E).compr₂ (trace K W)

theorem trPair_inj : Function.Injective (trPair K W) := by
  intro X Y h
  ext x
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro d
  have he : trace K W (X * d.smulRight x) = trace K W (Y * d.smulRight x) :=
    LinearMap.congr_fun h (d.smulRight x)
  have heq (Z : E) : Z * d.smulRight x = d.smulRight (Z x) := by
    ext y
    rw [mul_apply_eq_comp,smulRight_apply,map_smul,smulRight_apply]
  rw [heq,heq,trace_smulRight,trace_smulRight] at he
  rw [map_sub,he,sub_self]

def trEquiv : E ≃ₗ[K] Dual K E := LinearEquiv.ofInjectiveOfFinrankEq
  (trPair K W) (trPair_inj K W) Subspace.dual_finrank_eq.symm

def decode : E ⊗[K] E ≃ₗ[K] End K E :=
  (TensorProduct.comm K E E).trans
    ((TensorProduct.congr (trEquiv K W) (LinearEquiv.refl K E)).trans
      (dualTensorHomEquiv K E E))

theorem decode_apply (X Y Z : E) :
    decode K W (X ⊗ₜ[K] Y) Z = trace K W (Z * Y) • X := by
  rw [trace_mul_comm]
  rfl

theorem decode_conj (u : W ≃ₗ[K] W) (t : E ⊗[K] E) (Z : E) :
    decode K W (TensorProduct.congr u.conj u.conj t) (u.conj Z) =
      u.conj (decode K W t Z) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply,hx,hy]
  | tmul X Y =>
    have h : u.conj Z * u.conj Y = u.conj (Z * Y) :=
      (map_mul (u.conjAlgEquiv K) Z Y).symm
    rw [TensorProduct.congr_tmul,decode_apply,decode_apply,h,trace_conj',map_smul]

end Nilsson.Kuga
