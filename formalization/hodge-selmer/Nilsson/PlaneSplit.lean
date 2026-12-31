module

public import Nilsson.PlaneDual

/-!
A split projection yields a direct product with its kernel. If the
projection splits orthogonally, the complementary pairing is perfect.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Symplectic

open scoped Classical

variable {G H C : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

structure Split (H G : Type) [AddCommGroup H] [AddCommGroup G] where
  p : H →+ G
  s : G →+ H
  section_eq : ∀ x, p (s x) = x

variable (R : Split H G)

def Split.project : H →+ R.p.ker :=
  AddMonoidHom.mk' (fun x =>
    ⟨x - R.s (R.p x),AddMonoidHom.mem_ker.mpr (by rw [map_sub,R.section_eq,sub_self])⟩)
    (by
      intro x y
      apply Subtype.ext
      change x + y - R.s (R.p (x+y)) = (x-R.s (R.p x)) + (y-R.s (R.p y))
      rw [map_add,map_add]
      abel)

theorem Split.project_val (x : H) : (R.project x).val = x - R.s (R.p x) := rfl

theorem Split.project_fix (x : R.p.ker) : R.project x.val = x := by
  apply Subtype.ext
  rw [R.project_val,AddMonoidHom.mem_ker.mp x.property,map_zero,sub_zero]

def Split.equiv : H ≃+ G × R.p.ker where
  toFun x := (R.p x,R.project x)
  invFun u := u.2.val + R.s u.1
  left_inv x := sub_add_cancel x (R.s (R.p x))
  right_inv := by
    rintro ⟨g,k⟩
    have he : R.p (k.val + R.s g) = g := by
      rw [map_add,R.section_eq,AddMonoidHom.mem_ker.mp k.property,zero_add]
    refine Prod.ext he (Subtype.ext ?_)
    change (R.project (k.val + R.s g)).val = k.val
    rw [R.project_val,he,add_sub_cancel_right]
  map_add' x y := Prod.ext (map_add _ _ _) (map_add _ _ _)

theorem Split.lt [Finite H] [Finite G] [Nontrivial G] :
    Nat.card R.p.ker < Nat.card H := by
  rw [Nat.card_congr R.equiv.toEquiv,Nat.card_prod]
  exact lt_mul_of_one_lt_left Nat.card_pos Finite.one_lt_card

def Split.perfect (P : Perfect H C)
    (orth : ∀ g (k : R.p.ker), P.B (R.s g) k.val = 0) : Perfect (↥R.p.ker) C where
  B := pull R.p.ker.subtype P.B
  alt x := P.alt x.val
  iso := by
    constructor
    · have h (x : R.p.ker) (y : H) : P.B x.val (R.project y).val = P.B x.val y := by
        rw [R.project_val,map_sub,P.skew x.val (R.s _),orth,neg_zero,sub_zero]
      intro x y he
      apply Subtype.ext
      apply P.iso.1
      apply AddMonoidHom.ext
      intro z
      rw [← h x z,← h y z]
      exact DFunLike.congr_fun he (R.project z)
    intro f
    obtain ⟨x,hx⟩ := P.iso.2 (f.comp R.project)
    refine ⟨R.project x,AddMonoidHom.ext fun y => ?_⟩
    change P.B (R.project x).val y.val = f y
    rw [R.project_val,map_sub,AddMonoidHom.sub_apply,orth,sub_zero,hx,
      AddMonoidHom.comp_apply,R.project_fix]

end Nilsson.Symplectic
