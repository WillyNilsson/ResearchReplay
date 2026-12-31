module

public import Nilsson.ShaAffineConclusion

/-! No invariant vector in the plane and a nonzero torsor class imply
transitivity on all four roots. No classification of subgroups is used. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Action
open Module LinearMap Finset
open scoped Classical

variable {E Γ : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]
  {M : Plane E} (A : Action Γ M) (x : Γ → E) (hx : A.Cocycle x)

include hx

theorem roots_one (a : E) : A.roots x 1 a = a := by
  apply (A.roots x 1).injective
  rw [← A.roots_mul x hx,one_mul]

theorem roots_inv (g : Γ) (a : E) :
    A.roots x g⁻¹ (A.roots x g a) = a := by
  rw [← A.roots_mul x hx,inv_mul_cancel,A.roots_one x hx]

def stab (a : E) : Subgroup Γ where
  carrier := {g | A.roots x g a = a}
  one_mem' := A.roots_one x hx a
  mul_mem' := by
    intro g h hg hh
    change A.roots x (g*h) a = a
    rw [A.roots_mul x hx,show A.roots x h a = a from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change A.roots x g⁻¹ a = a
    exact (congrArg (A.roots x g⁻¹) (show A.roots x g a = a from hg).symm).trans
      (A.roots_inv x hx g a)

theorem invariant_constant (fixed : ∀ z, (∀ g, A.ρ g z = z) → z = 0)
    (nontrivial : A.cls x hx ≠ 0) (f : E → F) (inv : ∀ g, A.act x g f = f) :
    ∀ t, f t = f 0 := by
  have he (g : Γ) : slope f = A.ρ g (slope f) + (∑ t, f t) • x g := by
    rw [← A.slope_act,inv]
  have hsum : ∑ t, f t = 0 := by
    by_contra hn
    have hu := (show ∀ c : F, c ≠ 0 → c = 1 by decide) _ hn
    apply nontrivial
    rw [cls,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
    refine ⟨slope f,Subtype.ext (funext fun g => ?_)⟩
    change slope f + A.ρ g (slope f) = x g
    have hh := he g
    rw [hu,one_smul] at hh
    apply (show ∀ u v w : E, u = v + w → u + v = w from fun u v w h => by
      rw [h,add_comm v,add_assoc,ZModModule.add_self,add_zero])
    exact hh
  have hs : slope f = 0 := fixed _ fun g => by simpa only [hsum,zero_smul,add_zero] using (he g).symm
  intro t
  have h := congrFun (M.recover f hsum) t
  simpa only [Plane.affine,hs,map_zero,add_zero] using h

theorem transitive (fixed : ∀ z, (∀ g, A.ρ g z = z) → z = 0)
    (nontrivial : A.cls x hx ≠ 0) (a t : E) :
    ∃ g, A.roots x g a = t := by
  let f (z : E) : F := if ∃ g, A.roots x g a = z then 1 else 0
  have hinv (g : Γ) : A.act x g f = f := by
    ext z
    have he : (∃ h, A.roots x h a = (A.roots x g).symm z) ↔ ∃ h, A.roots x h a = z := by
      constructor
      · rintro ⟨h,hh⟩
        exact ⟨g*h,by rw [A.roots_mul x hx,hh,Equiv.apply_symm_apply]⟩
      rintro ⟨h,rfl⟩
      refine ⟨g⁻¹*h,?_⟩
      rw [(A.roots x g).eq_symm_apply,← A.roots_mul x hx,mul_inv_cancel_left]
    unfold act
    simp only [Function.comp_apply,f,he]
  have hc := A.invariant_constant x hx fixed nontrivial f hinv
  have ha : f a = 1 := ite_eq_left ⟨1,A.roots_one x hx a⟩
  have ht := (hc t).trans ((hc a).symm.trans ha)
  by_contra h
  exact zero_ne_one ((show f t = 0 from ite_eq_right h).symm.trans ht)

end Nilsson.ShaBase.Action
end
