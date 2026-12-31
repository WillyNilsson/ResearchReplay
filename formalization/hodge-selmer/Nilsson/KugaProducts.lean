module

public import Nilsson.KugaComm

/-! Composition and inversion of regular Clifford actions. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u v : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)
variable (g f : T ≃ₗ[K] T) (P : LinearMap.BilinForm K (CliffordAlgebra Q))

theorem Compatible.identity : Compatible Q 1 P :=
  ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem Compatible.product (hu : Compatible Q u P) (hv : Compatible Q v P) :
    Compatible Q (u * v) P where
  right a b := by rw [mul_apply_eq_comp,hv.right,hu.right,mul_apply_eq_comp]
  parity a := by rw [mul_apply_eq_comp,hv.parity,hu.parity,mul_apply_eq_comp]
  polar a b := by rw [mul_apply_eq_comp,mul_apply_eq_comp,hu.polar,hv.polar]

theorem Compatible.inverse (hu : Compatible Q u P) : Compatible Q u⁻¹ P :=
  Compatible.quotient Q 1 u P (Compatible.identity Q P) hu

theorem Action.identity : Action Q 1 1 := fun _ => rfl

theorem Action.product (hu : Action Q u g) (hv : Action Q v f) :
    Action Q (u * v) (g * f) := by
  intro t
  change u.conj (v.conj (left Q t)) = _
  rw [hv,hu,mul_apply_eq_comp]

theorem Action.inverse (hu : Action Q u g) : Action Q u⁻¹ g⁻¹ := by
  intro t
  apply u.conj.injective
  change u.conj (u.conj.symm (left Q t)) = u.conj (left Q (g.symm t))
  rw [LinearEquiv.apply_symm_apply,hu,LinearEquiv.apply_symm_apply]

variable (U : Set (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))

theorem compatible_group (hc : ∀ a ∈ U, Compatible Q a P)
    (hu : u ∈ Subgroup.closure U) : Compatible Q u P := by
  induction hu using Subgroup.closure_induction with
  | mem a ha => exact hc a ha
  | one => exact Compatible.identity Q P
  | mul a b _ _ ha hb => exact Compatible.product Q a b P ha hb
  | inv a _ ha => exact Compatible.inverse Q a P ha

end Nilsson.Kuga

