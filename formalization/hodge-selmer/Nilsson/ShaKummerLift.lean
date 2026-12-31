module

public import Nilsson.ShaKummerField

/-! Lift a cocycle on the four roots to compatible square roots
in the field and prove invariance of their product. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Action
open Kummer Finset
open scoped Classical

variable {E Γ L : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ] [Field L]
  {M : Plane E} (A : Action Γ M) (x y : Γ → E) (γ : Γ → F)
  (hx : A.Cocycle x) (hy : A.Cocycle y) (hγ : A.Gamma x y γ) (K : Kummer Γ L)

def Lift (u : E → L) :=
  ∀ g t, u (A.roots x g t) = Kummer.sign L (A.transport x y γ g t) * K.R g (u t)

include hx hy hγ in
theorem lift_exists [Fintype Γ] (a : E) (trans : ∀ t, ∃ g, A.roots x g a = t) :
    ∃ u : E → L, (∀ t, u t ≠ 0) ∧ A.Lift x y γ K u := by
  obtain ⟨w,hw,he⟩ := (K.restrict (A.stab x hx a)).eigen _
    (A.restriction_character x y γ hx hy hγ a)
  choose s hs using trans
  let u (t : E) := Kummer.sign L (A.transport x y γ (s t) a) * K.R (s t) w
  have hu (g : Γ) : u (A.roots x g a) = Kummer.sign L (A.transport x y γ g a) * K.R g w := by
    let h := s (A.roots x g a)
    have hh : A.roots x h a = A.roots x g a := hs _
    have hk : A.roots x (h⁻¹*g) a = a := by
      rw [A.roots_mul x hx,← hh,A.roots_inv x hx]
    have hl := he ⟨h⁻¹*g,hk⟩
    change K.R (h⁻¹*g) w = Kummer.sign L (A.transport x y γ (h⁻¹*g) a) * w at hl
    have hc := A.transport_mul x y γ hx hy hγ h (h⁻¹*g) a
    rw [mul_inv_cancel_left,hk] at hc
    have hf := K.mul h (h⁻¹*g) w
    rw [mul_inv_cancel_left,hl,map_mul,K.sign_map] at hf
    change Kummer.sign L (A.transport x y γ h a) * K.R h w = _
    rw [hc,hf,sign_add,mul_assoc,← mul_assoc (Kummer.sign L (A.transport x y γ (h⁻¹*g) a)),sign_sq,one_mul]
  refine ⟨u,fun t => mul_ne_zero (sign_ne _) ((map_ne_zero_iff (K.R (s t)) (K.R (s t)).injective).mpr hw),?_⟩
  intro g t
  have hh := hu (g*s t)
  rw [A.roots_mul x hx,hs,A.transport_mul x y γ hx hy hγ,hs,sign_add,K.mul] at hh
  conv_rhs => unfold u
  rw [hh,map_mul,K.sign_map,mul_assoc]

variable {A x y γ K} {u : E → L}
  (hu : A.Lift x y γ K u)

include hu

theorem Lift.square (g : Γ) (t : E) :
    K.R g (u t ^ 2) = u (A.roots x g t) ^ 2 := by
  rw [hu g t,mul_pow,show Kummer.sign L (A.transport x y γ g t) ^ 2 = 1 from
    (pow_two _).trans (sign_sq _),one_mul,map_pow]

theorem Lift.at_fixed (g : Γ) (t : E) (hg : A.roots x g t = t) :
    K.R g (u t) = Kummer.sign L (M.affine (γ g) (y g) t) * u t := by
  have hh := hu g t
  unfold transport at hh
  rw [hg] at hh
  conv_rhs => arg 2; rw [hh]
  rw [← mul_assoc,sign_sq,one_mul]

theorem Lift.product (g : Γ) : K.R g (∏ t, u t) = ∏ t, u t := by
  have hsum : ∑ t, A.transport x y γ g t = 0 :=
    (Equiv.sum_comp (A.roots x g) (M.affine (γ g) (y g))).trans (M.sum_affine _ _)
  have he := Equiv.prod_comp (A.roots x g) u
  simp_rw [hu g,prod_mul_distrib,sign_prod,hsum,sign_zero,one_mul] at he
  rw [map_prod,he]

end Nilsson.ShaBase.Action
end
