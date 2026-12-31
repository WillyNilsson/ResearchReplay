module

public import Nilsson.LengthsCircle

/-!
The algebraic support criterion for every finite level, including
realizability with minimal corank and determination of smaller levels.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

def Occurs (M : Type) [AddCommGroup M] (L c : ℕ) :=
  ∃ (H : Type) (_ : AddCommGroup H) (G : Type) (_ : AddCommGroup G) (_ : Finite G)
    (D : Family H G),
    Primary H ∧ Nonempty (Perfect G QZ) ∧ Nat.card (Tor D.π.ker 1) = 2^c ∧
    Nonempty (M ≃+ Level H L)

def level_prod (G : Type) [AddCommGroup G] (L : ℕ) :
    Level (G × G) L ≃+ Level G L × Level G L where
  toFun x := (⟨x.val.1,congrArg Prod.fst (show (2^L : ℕ) • x.val = 0 from x.property)⟩,
    ⟨x.val.2,congrArg Prod.snd (show (2^L : ℕ) • x.val = 0 from x.property)⟩)
  invFun x := ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def level_eq {L : ℕ} (h : ∀ x : G, (2^L : ℕ) • x = 0) : Level G L ≃+ G where
  toFun x := x.val
  invFun x := ⟨x,h x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem occurs_iff (M : Type) [AddCommGroup M] (L c : ℕ) :
    Occurs M L c ↔ Shape M L c := by
  constructor
  · rintro ⟨H,ag,G,ga,fg,D,hp,⟨P⟩,hc,⟨u⟩⟩
    have hg : Primary G := by
      intro x
      obtain ⟨y,rfl⟩ := D.onto x
      obtain ⟨j,hj⟩ := hp y
      exact ⟨j,by rw [← map_nsmul,hj,map_zero]⟩
    obtain ⟨A,aa,fa,⟨e⟩⟩ := P.isDouble hg
    obtain ⟨d⟩ := D.level_shape hc L
    refine ⟨Level A L,inferInstance,inferInstance,level_killed _,⟨?_⟩⟩
    exact (u.trans d).trans ((AddEquiv.refl _).prodCongr
      ((transport e L).trans (level_prod A L)))
  rintro ⟨G,ga,fg,hk,⟨u⟩⟩
  have gp : Primary G := fun x => ⟨L,hk x⟩
  have hp := gp.square
  let D := split c (G × G)
  have hc : Nat.card (Tor D.π.ker 1) = 2^c :=
    (tor_card (split_kernel c (G × G)) _).trans (points_card c)
  have hP := (rational_classification hp).mpr ⟨G,ga,fg,⟨AddEquiv.refl _⟩⟩
  obtain ⟨d⟩ := D.level_shape hc L
  refine ⟨_,_,G × G,inferInstance,inferInstance,D,(points_primary c).prod hp,hP,hc,⟨?_⟩⟩
  let f := (level_prod G L).trans ((level_eq hk).prodCongr (level_eq hk))
  exact u.trans (d.trans ((AddEquiv.refl _).prodCongr f)).symm

variable {ι : Type} [Fintype ι]

theorem necessary (d : ι → ℕ) (hd : ∀ i, 0 < d i) (L c : ℕ) (hl : 0 < L)
    (h : Occurs (Product d) L c) :
    Paired L d ∧ mult d L % 2 = c % 2 ∧ Fintype.card ι % 2 = c % 2 :=
  shape_invariants d hd L c hl ((occurs_iff _ _ _).mp h)

theorem support (d : ι → ℕ) (hd : ∀ i, 0 < d i) (L : ℕ) (hl : 0 < L) :
    (∃ c, Occurs (Product d) L c) ↔ Paired L d := by
  constructor
  · rintro ⟨c,hc⟩
    exact (necessary d hd L c hl hc).1
  intro hp
  obtain ⟨c,_,hc⟩ := (support_iff d hd L hl).mpr hp
  exact ⟨c,(occurs_iff _ _ _).mpr hc⟩

theorem minimal (d : ι → ℕ) (hd : ∀ i, 0 < d i) (L : ℕ) (hl : 0 < L) :
    Occurs (Product d) L (Fintype.card ι % 2) ↔ Paired L d := by
  constructor
  · exact fun h => (necessary d hd _ _ hl h).1
  intro hp
  obtain ⟨c,hc,hs⟩ := (support_iff d hd L hl).mpr hp
  rw [(shape_necessary d hd L c hl hc hs).2.2]
  exact (occurs_iff _ _ _).mpr hs

end Nilsson.Lengths
