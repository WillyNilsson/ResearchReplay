module

public import Nilsson.LengthsShapes

/-!
Reconstruction from a surjection whose kernel is the two-torsion,
with the quadratic extension application in mind.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

structure Descend (H G : Type) [AddCommGroup H] [AddCommGroup G] where
  q : H →+ G
  onto : Function.Surjective q
  exactness : ∀ x, q x = 0 ↔ (2 : ℕ) • x = 0

variable (D : Descend H G)

theorem Descend.tor_iff (j : ℕ) (x : H) :
    (2^(j+1) : ℕ) • x = 0 ↔ (2^j : ℕ) • D.q x = 0 := by
  rw [pow_succ',mul_smul,← D.exactness,map_nsmul]

def Descend.section' : G → H := Function.surjInv D.onto

theorem Descend.section_eq (x : G) : D.q (D.section' x) = x :=
  Function.rightInverse_surjInv D.onto x

theorem Descend.shift (x : H) (y : H) (h : D.q x = D.q y) :
    (2^1 : ℕ) • (x-y) = 0 := by
  rw [pow_one,← D.exactness,map_sub,h,sub_self]

include D in
theorem Descend.finite [Finite G] [Finite (Tor H 1)] : Finite H := by
  let f : H → G × Tor H 1 := fun x => (D.q x,
    ⟨x - D.section' (D.q x),D.shift _ _ (D.section_eq _).symm⟩)
  apply Finite.of_injective f
  intro x y he
  have hq : D.q x = D.q y := congrArg Prod.fst he
  have hu : x-D.section' (D.q x) = y-D.section' (D.q y) := congrArg (fun z => z.2.val) he
  rw [hq] at hu
  exact sub_left_inj.mp hu

def Descend.fibers (j : ℕ) : Tor H (j+1) ≃ Tor G j × Tor H 1 where
  toFun x := (⟨D.q x.val,(D.tor_iff j _).mp x.property⟩,
    ⟨x.val - D.section' (D.q x.val),D.shift _ _ (D.section_eq _).symm⟩)
  invFun u := ⟨u.2.val + D.section' u.1.val,(D.tor_iff j _).mpr (by
    have hu : D.q u.2.val = 0 := (D.exactness _).mpr (by simpa only [pow_one] using u.2.property)
    rw [map_add,hu,D.section_eq,zero_add,u.1.property])⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv u := by
    have he : D.q (u.2.val + D.section' u.1.val) = u.1.val := by
      have hu : D.q u.2.val = 0 := (D.exactness _).mpr (by simpa only [pow_one] using u.2.property)
      rw [map_add,hu,D.section_eq,zero_add]
    refine Prod.ext (Subtype.ext he) (Subtype.ext ?_)
    change u.2.val + D.section' u.1.val - D.section' (D.q (u.2.val + D.section' u.1.val)) =
      u.2.val
    rw [he,add_sub_cancel_right]

include D in
theorem Descend.tor_card (j : ℕ) :
    Nat.card (Tor H (j+1)) = Nat.card (Tor G j) * Nat.card (Tor H 1) :=
  (Nat.card_congr (D.fibers j)).trans (Nat.card_prod _ _)

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem compare [Finite H] [Finite G] (hp : Primary H) (gp : Primary G)
    (d : Descend H A) (e : Descend G B)
    (f : A ≃+ B) (h : Nat.card (Tor H 1) = Nat.card (Tor G 1)) :
    Nonempty (H ≃+ G) := by
  apply (determine hp gp).mpr
  rintro (_|j)
  · have z (T : Type) [AddCommGroup T] : Nat.card (Tor T 0) = 1 := by
      simp [Tor]
    rw [z,z]
  rw [d.tor_card,e.tor_card,h,tor_card f]

def twice (H : Type) [AddCommGroup H] : H →+ H :=
  AddMonoidHom.mk' (fun x => (2 : ℕ) • x) (smul_add _)

abbrev Doubles (H : Type) [AddCommGroup H] := (twice H).range

def doubleQuotient (H : Type) [AddCommGroup H] : Descend H (Doubles H) where
  q := (twice H).rangeRestrict
  onto := (twice H).rangeRestrict_surjective
  exactness _ := ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

def Descend.square : Descend (H × H) (G × G) where
  q := D.q.prodMap D.q
  onto := fun p => ⟨(D.section' p.1,D.section' p.2),Prod.ext (D.section_eq _) (D.section_eq _)⟩
  exactness x := by
    constructor
    · intro he
      exact Prod.ext ((D.exactness _).mp (congrArg Prod.fst he))
        ((D.exactness _).mp (congrArg Prod.snd he))
    intro he
    exact Prod.ext ((D.exactness _).mpr (congrArg Prod.fst he))
      ((D.exactness _).mpr (congrArg Prod.snd he))

theorem Primary.square (h : Primary G) : Primary (G × G) := by
  rintro ⟨x,y⟩
  obtain ⟨j,hj⟩ := h x
  obtain ⟨k,hk⟩ := h y
  refine ⟨j+k,Prod.ext ?_ ?_⟩
  · change (2^(j+k) : ℕ) • x = 0
    rw [pow_add,mul_comm,mul_smul,hj,smul_zero]
  change (2^(j+k) : ℕ) • y = 0
  rw [pow_add,mul_smul,hk,smul_zero]

end Nilsson.Lengths
