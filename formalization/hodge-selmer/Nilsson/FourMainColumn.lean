module

public import Nilsson.FourMainCompare
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Determinant

/-! # Columns, simple actions, and Schur reduction -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module

variable {G K I : Type*} [Group G] [Field K]

structure Column (G K : Type*) [Group G] [Field K] where
  V : Type*
  [add : AddCommGroup V]
  [mod : Module K V]
  [fin : FiniteDimensional K V]
  [nontriv : Nontrivial V]
  act : G →* V ≃ₗ[K] V

attribute [instance] Column.add Column.mod Column.fin Column.nontriv

namespace Column

variable (X : Column G K)

def Scalar (g : G) (z : Kˣ) : Prop := ∀ v, X.act g v = (z:K) • v
def Fix (g : G) : Prop := ∀ v, X.act g v = v

theorem scalar_fix (g : G) : X.Scalar g 1 ↔ X.Fix g := by simp [Scalar,Fix]

theorem scalar_adjust {X : Column G K} {g h : G} {z : Kˣ}
    (hg : X.Scalar g z) (hh : X.Scalar h z) : X.Fix (h⁻¹ * g) := by
  intro v
  apply (X.act h).injective
  change (X.act h * X.act (h⁻¹ * g)) v = _
  rw [← map_mul,mul_inv_cancel_left,hg,hh]

theorem scalar_det {X : Column G K} {g : G} {z : Kˣ} (hg : X.Scalar g z) :
    (LinearEquiv.det (X.act g) : Kˣ) = z ^ finrank K X.V := by
  apply Units.ext
  have he : (X.act g).toLinearMap = (z:K) • LinearMap.id := LinearMap.ext hg
  rw [LinearEquiv.coe_det, he, LinearMap.det_smul, LinearMap.det_id, mul_one]
  simp

/-- An absolutely irreducible column of a split Lie algebra over K.
For the scalar conclusion we only need the indexed family of operators. -/
def Simple {J : Type*} (ρ : J → Module.End K X.V) : Prop :=
  ∀ W : Submodule K X.V, (∀ a v, v ∈ W → ρ a v ∈ W) → W = ⊥ ∨ W = ⊤

theorem Simple.schur [IsAlgClosed K] {X : Column G K} {J : Type*}
    {ρ : J → Module.End K X.V} (h : X.Simple ρ) (g : G)
    (comm : ∀ a v, X.act g (ρ a v) = ρ a (X.act g v)) :
    ∃ z, X.Scalar g z := by
  let e : Module.End K X.V := (X.act g).toLinearMap
  obtain ⟨z,hz⟩ := e.exists_eigenvalue
  have hall : e.eigenspace z = ⊤ := by
    refine (h _ ?_).resolve_left hz
    intro a v hv
    have hh := Module.End.mem_eigenspace_iff.mp hv
    change X.act g v = _ at hh
    apply Module.End.mem_eigenspace_iff.mpr
    change X.act g (ρ a v) = _
    rw [comm,hh,map_smul]
  have he (v : X.V) : X.act g v = z • v :=
    Module.End.mem_eigenspace_iff.mp (show v ∈ e.eigenspace z by rw [hall]; trivial)
  have hn : z ≠ 0 := by
    intro h0
    obtain ⟨v,hv⟩ := exists_ne (0 : X.V)
    exact hv ((X.act g).injective (by rw [he,h0,zero_smul,map_zero]))
  exact ⟨Units.mk0 z hn,he⟩

end Column
end Nilsson.FourMain

#print axioms Nilsson.FourMain.Column.Simple.schur
#print axioms Nilsson.FourMain.Column.scalar_det
