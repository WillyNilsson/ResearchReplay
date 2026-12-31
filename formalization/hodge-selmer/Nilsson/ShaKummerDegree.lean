module

public import Nilsson.ShaKummerLift
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity

/-! The fixed field of a root is quartic and its norm is the product
indexed by that root's four conjugates. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Action
open IntermediateField Module
open scoped Classical

variable {E Γ k L : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]
  [Field k] [Field L] [Algebra k L] {M : Plane E}

theorem orbit_card (A : Action Γ M) (x : Γ → E) (hx : A.Cocycle x)
    (a : E) (s : E → Γ) (hs : ∀ t, A.roots x (s t) a = t) :
    Nat.card Γ = Fintype.card E * Nat.card (A.stab x hx a) := by
  let t (g : Γ) := A.roots x g a
  let p : Γ ≃ E × A.stab x hx a := {
    toFun g := (t g,⟨(s (t g))⁻¹*g,by
      change A.roots x ((s (t g))⁻¹*g) a = a
      rw [A.roots_mul x hx]
      change A.roots x (s (t g))⁻¹ (t g) = a
      exact (congrArg (A.roots x (s (t g))⁻¹) (hs (t g)).symm).trans
        (A.roots_inv x hx _ a)⟩)
    invFun u := s u.1 * u.2.val
    left_inv g := mul_inv_cancel_left _ g
    right_inv := by
      rintro ⟨b,h⟩
      have hh : t (s b * h.val) = b := by
        unfold t
        rw [A.roots_mul x hx,show A.roots x h.val a = a from h.property,hs]
      exact Prod.ext hh (Subtype.ext (show (s (t (s b * h.val)))⁻¹ * (s b * h.val) = h.val by
        rw [hh,inv_mul_cancel_left])) }
  rw [Nat.card_congr p,Nat.card_prod,Nat.card_eq_fintype_card (α := E)]

variable [FiniteDimensional k L] [IsGalois k L]
  (A : Action Gal(L/k) M) (x : Gal(L/k) → E) (hx : A.Cocycle x) (a : E)
  (s : E → Gal(L/k)) (hs : ∀ t, A.roots x (s t) a = t)
include hs

theorem quartic : finrank k (fixedField (A.stab x hx a)) = 4 := by
  apply Nat.eq_of_mul_eq_mul_right (finrank_pos (R := fixedField (A.stab x hx a)) (M := L))
  rw [finrank_mul_finrank,← IsGalois.card_aut_eq_finrank,finrank_fixedField_eq_card,
    A.orbit_card x hx a s hs,M.four]

omit hs [IsGalois k L] in
theorem same_iff (g h : Gal(L/k)) :
    A.roots x g a = A.roots x h a ↔
      ∀ z : fixedField (A.stab x hx a), g (z : L) = h (z : L) := by
  constructor
  · intro he z
    have hh : g⁻¹ * h ∈ A.stab x hx a := by
      change A.roots x (g⁻¹*h) a = a
      rw [A.roots_mul x hx,← he,A.roots_inv x hx]
    have hm := (mem_fixedField_iff _ _).mp z.property _ hh
    apply g.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    exact hm.symm
  intro he
  have hh : g⁻¹ * h ∈ A.stab x hx a := by
    rw [← fixingSubgroup_fixedField (A.stab x hx a)]
    intro u
    rw [AlgEquiv.smul_def,AlgEquiv.mul_apply,← he u,← AlgEquiv.mul_apply,inv_mul_cancel]
    rfl
  have hg : A.roots x (g⁻¹ * h) a = a := hh
  have hj := congrArg (A.roots x g) hg
  rw [← A.roots_mul x hx,mul_inv_cancel_left] at hj
  exact hj.symm

theorem conjugates {Ω : Type*} [Field Ω] [Algebra k Ω] (i : L →ₐ[k] Ω) :
    Function.Bijective (fun t => i.comp
      ((s t).toAlgHom.comp (fixedField (A.stab x hx a)).val)) := by
  let B := fixedField (A.stab x hx a)
  let σ : E → B →ₐ[k] Ω := fun t => i.comp ((s t).toAlgHom.comp B.val)
  have hi : Function.Injective σ := by
    intro b c h
    have he := (A.same_iff x hx a (s b) (s c)).mpr
      (fun z => i.injective (DFunLike.congr_fun h z))
    rwa [hs,hs] at he
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨hi,le_antisymm (Nat.card_le_card_of_injective σ hi) ?_⟩
  refine (card_algHom_le_finrank k B _).trans ?_
  rw [Nat.card_eq_fintype_card,M.four]
  exact (A.quartic x hx a s hs).le

theorem quartic_norm (z : fixedField (A.stab x hx a)) :
    algebraMap k L (Algebra.norm k z) = ∏ t, s t (z : L) := by
  let B := fixedField (A.stab x hx a)
  let σ : E → B →ₐ[k] AlgebraicClosure L :=
    fun t => (IsScalarTower.toAlgHom k L _).comp ((s t).toAlgHom.comp B.val)
  have hb : Function.Bijective σ := A.conjugates x hx a s hs (IsScalarTower.toAlgHom k L _)
  have := Algebra.isSeparable_tower_bot_of_isSeparable k B L
  apply (algebraMap L (AlgebraicClosure L)).injective
  rw [← IsScalarTower.algebraMap_apply,Algebra.norm_eq_prod_embeddings,map_prod,
    ← Equiv.prod_comp (Equiv.ofBijective σ hb)]
  rfl

end Nilsson.ShaBase.Action
end
