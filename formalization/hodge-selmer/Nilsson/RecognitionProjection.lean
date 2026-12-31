module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Orthogonal projection onto a subspace with perfect restricted
pairing. The ambient bilinear pairing may be asymmetric. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : LinearMap.BilinForm K V) (S : Submodule K V)

def Regular : Prop := ∀ x ∈ S, (∀ y ∈ S, F y x = 0) → x = 0

def evaluation : V →ₗ[K] Dual K S := (LinearMap.comp (F : V →ₗ[K] Dual K V) S.subtype).flip

theorem regular_inj (h : Regular F S) : Function.Injective ((evaluation F S).comp S.subtype) := by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h _ (S.sub_mem x.property y.property)
  intro z hz
  rw [map_sub,sub_eq_zero]
  exact LinearMap.congr_fun he ⟨z,hz⟩

variable [FiniteDimensional K V] (h : Regular F S)

def pairing : S ≃ₗ[K] Dual K S :=
  LinearEquiv.ofInjectiveOfFinrankEq _ (regular_inj F S h) Subspace.dual_finrank_eq.symm

def project : V →ₗ[K] V :=
  S.subtype.comp ((pairing F S h).symm.toLinearMap.comp (evaluation F S))

theorem project_mem (x : V) : project F S h x ∈ S :=
  ((pairing F S h).symm (evaluation F S x)).property

theorem project_test (x : V) (y : V) (hy : y ∈ S) :
    F y (project F S h x) = F y x :=
  LinearMap.congr_fun ((pairing F S h).apply_symm_apply (evaluation F S x)) ⟨y,hy⟩

theorem project_eq (x z : V) (hz : z ∈ S) (he : ∀ y ∈ S, F y z = F y x) :
    project F S h x = z := by
  apply sub_eq_zero.mp
  apply h _ (S.sub_mem (project_mem F S h x) hz)
  intro y hy
  rw [map_sub,project_test F S h _ _ hy,he y hy,sub_self]

theorem project_fixed (x : V) (hx : x ∈ S) : project F S h x = x :=
  project_eq F S h x x hx (fun _ _ => rfl)

end Nilsson.Recognition

