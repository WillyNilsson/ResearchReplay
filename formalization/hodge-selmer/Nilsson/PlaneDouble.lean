module

public import Nilsson.PlaneDual

/-!
Conversely, an arbitrary double admits a perfect alternating pairing
with values in the cyclic group of the common exponent bound.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Symplectic

open scoped Classical

variable {G H C : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

def SelfDual.alternating (T : SelfDual H C) : H × H →+ H × H →+ C :=
  AddMonoidHom.mk' (fun x =>
    (T.D x.1).comp (AddMonoidHom.snd _ _) - (T.D x.2).comp (AddMonoidHom.fst _ _))
    (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change T.D (x.1+y.1) z.2 - T.D (x.2+y.2) z.1 =
        T.D x.1 z.2 - T.D x.2 z.1 + (T.D y.1 z.2 - T.D y.2 z.1)
      simp only [map_add,AddMonoidHom.add_apply]
      abel)

theorem SelfDual.alt_apply (T : SelfDual H C) (x y : H × H) :
    T.alternating x y = T.D x.1 y.2 - T.D x.2 y.1 := rfl

def SelfDual.symplectic (T : SelfDual H C) : Perfect (H × H) C where
  B := T.alternating
  alt x := by rw [T.alt_apply,T.symm,sub_self]
  iso := by
    constructor
    · intro x y he
      apply Prod.ext
      · apply T.iso.1
        apply AddMonoidHom.ext
        intro z
        have h := DFunLike.congr_fun he (0,z)
        simpa only [T.alt_apply,map_zero,sub_zero] using h
      apply T.iso.1
      apply AddMonoidHom.ext
      intro z
      have h := DFunLike.congr_fun he (z,0)
      simpa only [T.alt_apply,map_zero,zero_sub,neg_inj] using h
    intro f
    let fst : H →+ H × H := AddMonoidHom.mk' (fun x => (x,0))
      (fun _ _ => Prod.ext rfl (zero_add _).symm)
    let snd : H →+ H × H := AddMonoidHom.mk' (fun x => (0,x))
      (fun _ _ => Prod.ext (zero_add _).symm rfl)
    obtain ⟨x,hx⟩ := T.iso.2 (f.comp snd)
    obtain ⟨y,hy⟩ := T.iso.2 (-(f.comp fst))
    refine ⟨(x,y),AddMonoidHom.ext fun z => ?_⟩
    rw [T.alt_apply,hx,hy]
    change f (0,z.2) - -f (z.1,0) = f z
    rw [sub_neg_eq_add,← map_add]
    simp

theorem double_perfect [Finite G] (q : ℕ) (killed : ∀ x : G, (2^q : ℕ) • x = 0)
    (e : H ≃+ G × G) : Nonempty (Perfect H (ZMod (2^q))) := by
  obtain ⟨T⟩ := dual_exists G q killed
  exact ⟨T.symplectic.rebase e⟩
end Nilsson.Symplectic
