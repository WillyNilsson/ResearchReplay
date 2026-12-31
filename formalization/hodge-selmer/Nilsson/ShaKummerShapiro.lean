module

public import Nilsson.ShaKummerTransitive
import Mathlib.Tactic.Abel

/-! The degree-one Shapiro implication, proved directly by a
transversal of the four-point torsor. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Action
open Module LinearMap
open scoped Classical

variable {E Γ : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]
  {M : Plane E} (A : Action Γ M) (x y : Γ → E) (γ : Γ → F)
  (hx : A.Cocycle x) (hy : A.Cocycle y) (hγ : A.Gamma x y γ)

def transport (g : Γ) (t : E) := M.affine (γ g) (y g) (A.roots x g t)

include hx hy hγ

theorem transport_mul (g h : Γ) (t : E) :
    A.transport x y γ (g*h) t =
      A.transport x y γ g (A.roots x h t) + A.transport x y γ h t := by
  unfold transport
  rw [A.roots_mul x hx,A.affine_cocycle x y γ hy hγ,Pi.add_apply,act,
    Function.comp_apply,Equiv.symm_apply_apply]

theorem restriction_character (a : E) :
    Character (fun g : A.stab x hx a => A.transport x y γ g.val a) := by
  intro g h
  have he := A.transport_mul x y γ hx hy hγ g.val h.val a
  rw [show A.roots x h.val a = a from h.property] at he
  exact he

theorem shapiro (a : E) (trans : ∀ t, ∃ g, A.roots x g a = t)
    (χ : Γ → F) (hχ : Character χ)
    (he : ∀ g : A.stab x hx a, A.transport x y γ g.val a = χ g.val) :
    A.ScalarClass x y γ := by
  choose s hs using trans
  let f (t : E) := A.transport x y γ (s t) a + χ (s t)
  have hf (g : Γ) : f (A.roots x g a) = A.transport x y γ g a + χ g := by
    let h := s (A.roots x g a)
    have hh : A.roots x h a = A.roots x g a := hs _
    have hk : A.roots x (h⁻¹*g) a = a := by
      rw [A.roots_mul x hx,← hh,A.roots_inv x hx]
    have hl := he ⟨h⁻¹*g,hk⟩
    change A.transport x y γ (h⁻¹*g) a = χ (h⁻¹*g) at hl
    have hu := A.transport_mul x y γ hx hy hγ h (h⁻¹*g) a
    rw [mul_inv_cancel_left,hk,hl] at hu
    have hv := hχ h (h⁻¹*g)
    rw [mul_inv_cancel_left] at hv
    change A.transport x y γ h a + χ h = _
    rw [hu,hv,add_add_add_comm,ZModModule.add_self,add_zero]
  refine ⟨f,χ,fun g => ?_⟩
  ext u
  obtain ⟨t,rfl⟩ := (A.roots x g).surjective u
  rw [Pi.add_apply,Pi.add_apply,act,Function.comp_apply,Equiv.symm_apply_apply]
  change A.transport x y γ g t = f (A.roots x g t) + f t + χ g
  have hh := hf (g * s t)
  rw [A.roots_mul x hx,hs,A.transport_mul x y γ hx hy hγ,hs,hχ] at hh
  rw [hh]
  unfold f
  calc
    _ = A.transport x y γ g t + (A.transport x y γ (s t) a + A.transport x y γ (s t) a) +
        (χ (s t) + χ (s t)) + (χ g + χ g) := by
      rw [ZModModule.add_self,ZModModule.add_self,ZModModule.add_self,add_zero,add_zero,add_zero]
    _ = _ := by abel

theorem not_extended (fixed : ∀ z, (∀ g, A.ρ g z = z) → z = 0)
    (hi : LinearIndependent F ![A.cls x hx,A.cls y hy]) (a : E)
    (χ : Γ → F) (hχ : Character χ) :
    ¬ ∀ g : A.stab x hx a, A.transport x y γ g.val a = χ g.val := by
  have ht := A.transitive x hx fixed (show A.cls x hx ≠ 0 from hi.ne_zero 0) a
  exact fun he => A.nonscalar x y γ hx hy hi (A.shapiro x y γ hx hy hγ a ht χ hχ he)

end Nilsson.ShaBase.Action
end
