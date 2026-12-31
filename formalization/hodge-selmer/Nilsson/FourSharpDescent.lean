module

public import Nilsson.FourSharpField
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Field extension, coordinate projection and descent for standard inputs -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Standard

open Finset
open scoped TensorProduct

variable {k Ω M V : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup M] [Module k M] [AddCommGroup V] [Module Ω V]

theorem extend_embedding [Normal k Ω] {E F : IntermediateField k Ω} (h : E ≤ F)
    (σ : E →ₐ[k] Ω) : ∃ τ : F →ₐ[k] Ω, τ.comp (IntermediateField.inclusion h) = σ := by
  refine ⟨(σ.liftNormal Ω).comp F.val,?_⟩
  apply AlgHom.ext
  intro x
  exact σ.liftNormal_commutes Ω x

/-- All slots use the same nonzero coordinate of the extending
eigenline. Multilinearity cancels the scale introduced in the
projection. The target space B can represent all inputs already
generated over the ground field. -/
theorem coordinate [Module Ω M] {D J : Type*} [Fintype D]
    (B : Submodule Ω M) (u : D → V) (f : (D → V) →ₘₗ[Ω] M)
    (a : J → Ω) (ha : a ≠ 0)
    (h : ∀ j, f (fun i => a j • u i) ∈ B) : f u ∈ B := by
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! hn
    exact ha (funext hn)
  have he := h j
  rw [MultilinearMap.map_smul_univ f (fun _ => a j),prod_const,card_univ] at he
  exact (B.smul_mem_iff (pow_ne_zero _ hj)).mp he

theorem descend_submodule (Ω : Type*) [Field Ω] [Algebra k Ω]
    {A B : Submodule k M} (h : A.baseChange Ω ≤ B.baseChange Ω) : A ≤ B := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1:Ω) ≠ 0)
  let p := (TensorProduct.lid k M).toLinearMap.comp (l.rTensor M)
  have he (z : Ω) (x : M) : p (z ⊗ₜ[k] x) = l z • x := rfl
  have hh (t : Ω ⊗[k] B) : p (B.subtype.baseChange Ω t) ∈ B := by
    induction t using TensorProduct.inductionOn with
    | tmul z x =>
      rw [LinearMap.baseChange_tmul,he]
      exact B.smul_mem _ x.property
    | add x y hx hy =>
      rw [map_add,map_add]
      exact B.add_mem hx hy
  intro x hx
  obtain ⟨t,ht⟩ := h (Submodule.tmul_mem_baseChange_of_mem (1:Ω) hx)
  have hs := hh t
  rwa [ht,he,hl,one_smul] at hs

/-- Conditional sufficient direction of Theorem field at a fixed
pair (E,d). Eigenspaces after scalar extension are presented by
multilinear determinant tensors. Projecting each slot to any fixed
coordinate at an available extending embedding gives generated
tensors. The conclusion is over the original coefficient field. -/
theorem descend [Normal k Ω] {I : Type*}
    (E : IntermediateField k Ω) (d : ℕ) (F : I → IntermediateField k Ω)
    (rank : I → ℕ) (covers : ∃ j, rank j = d ∧ E ≤ F j)
    (A B : Submodule k M)
    (f : (E →ₐ[k] Ω) → (Fin (2*d) → V) →ₘₗ[Ω] (Ω ⊗[k] M))
    (u : (E →ₐ[k] Ω) → Fin (2*d) → V)
    (split : A.baseChange Ω ≤ Submodule.span Ω (Set.range fun σ => f σ (u σ)))
    (project : ∀ j, rank j = d → ∀ h : E ≤ F j, ∀ τ : F j →ₐ[k] Ω,
      let σ := τ.comp (IntermediateField.inclusion h)
      ∃ (J : Type) (a : J → Ω), a ≠ 0 ∧
        ∀ l, f σ (fun i => a l • u σ i) ∈ B.baseChange Ω) :
    A ≤ B := by
  obtain ⟨j,hj,h⟩ := covers
  apply descend_submodule Ω
  apply le_trans split
  apply Submodule.span_le.mpr
  rintro _ ⟨σ,rfl⟩
  obtain ⟨τ,rfl⟩ := extend_embedding h σ
  obtain ⟨J,a,ha,he⟩ := project j hj h τ
  exact coordinate _ _ _ a ha he

end Nilsson.FourSharp.Standard

#print axioms Nilsson.FourSharp.Standard.extend_embedding
#print axioms Nilsson.FourSharp.Standard.coordinate
#print axioms Nilsson.FourSharp.Standard.descend_submodule
#print axioms Nilsson.FourSharp.Standard.descend
