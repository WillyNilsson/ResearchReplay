module

public import Nilsson.KugaPolarDual
public import Nilsson.KugaTensor

/-! The exact four-slot stabilizer. The input to a tensor recognition
theorem can now be given by actual invariant tensors in two slots and
the single polarized trace projector in four slots. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u v : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)

variable (D : CliffordAlgebra Q ≃ₗ[K] Dual K (CliffordAlgebra Q))
variable (H : Subgroup (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))
open scoped TensorProduct
local notation "CC" => C ⊗[K] C
attribute [local instance] finite

def fourth : CC ⊗[K] CC := (four D).symm (tensor Q hn)

def FixTwo : Prop :=
  ∀ Z : CC, (∀ v ∈ H, TensorProduct.congr v v Z = Z) → TensorProduct.congr u u Z = Z

omit [CharZero K] [FiniteDimensional K T] in
theorem conj_iff (X : End K C) : u.conj X = X ↔ ∀ x, u (X x) = X (u x) := by
  constructor
  · intro h x
    have e := LinearMap.congr_fun h (u x)
    rwa [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at e
  · intro h
    ext x
    rw [LinearEquiv.conj_apply_apply,h,LinearEquiv.apply_symm_apply]

theorem two_iff (hH : ∀ v ∈ H, ∀ x y, D (v x) (v y) = D x y) :
    FixTwo Q u H ↔ (∀ x y, D (u x) (u y) = D x y) ∧ DoubleComm Q u H := by
  constructor
  · intro h
    have hp := (coform_iff D u).mp
      (h _ (fun v hv => (coform_iff D v).mpr (hH v hv)))
    refine ⟨hp,?_⟩
    intro X hx
    apply (conj_iff Q u X).mp
    obtain ⟨Z,rfl⟩ := (two D).surjective X
    rw [← two_conj D u hp]
    apply congrArg (two D)
    apply h
    intro v hv
    apply (two D).injective
    rw [two_conj D v (hH v hv)]
    exact (conj_iff Q v _).mpr (hx v hv)
  · rintro ⟨hp,hc⟩ Z hz
    apply (two D).injective
    rw [two_conj D u hp]
    apply (conj_iff Q u _).mpr
    apply hc
    intro v hv
    apply (conj_iff Q v _).mp
    rw [← two_conj D v (hH v hv),hz v hv]

theorem four_slots {I J : Type*} (N : Submodule K T) (S : I → Submodule K T)
    (p q : J → End K T) (d : Data Q D.toLinearMap H N S p q) :
    u ∈ H ↔ FixTwo Q u H ∧ diagonal u (fourth Q hn D) = fourth Q hn D := by
  have hH : ∀ v ∈ H, ∀ x y, D (v x) (v y) = D x y := fun v hv => (d.sym v hv).polar
  rw [two_iff Q u D H hH,tensor_stabilizer Q hn u D.toLinearMap H N S p q d]
  unfold fourth
  constructor
  · rintro ⟨hp,hc,h⟩
    exact ⟨⟨hp,hc⟩,(four_fix D u hp _).mpr h⟩
  · rintro ⟨⟨hp,hc⟩,h⟩
    exact ⟨hp,hc,(four_fix D u hp _).mp h⟩

end Nilsson.Kuga
