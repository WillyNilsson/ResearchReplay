module

public import Nilsson.MomentSignLift
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Affine action and local stabilizers of oriented lifts

In the coordinates (c,z) for the function t ↦ c + e(t,z), the
affine Galois action on the torsor produces the off-diagonal cup
product. This computes the connecting map and stabilizer.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign

variable {G M : Type*} [Group G] [AddCommGroup M] [Module F M]

namespace Coeff
variable (R : Coeff G M)

def eval (p : F × M) (t : M) := p.1 + R.e t p.2

def oriented (x : G → M) (g : G) (p : F × M) :=
  (p.1 + R.right x p.2 g,R.act g p.2)

theorem oriented_eval (x : G → M) (g : G) (p : F × M) (t : M) :
    R.eval (R.oriented x g p) (R.act g t + x g) = R.eval p t := by
  simp only [eval,oriented,right,map_add,LinearMap.add_apply,R.inv]
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

theorem oriented_mul {x : G → M} (hx : R.Cocy x) (g h : G) (p : F × M) :
    R.oriented x (g*h) p = R.oriented x g (R.oriented x h p) := by
  simp only [oriented,right,hx g h,map_add,R.mul,LinearMap.add_apply,R.inv]
  rw [add_comm (R.e (x g) _),add_assoc]

theorem oriented_cocycle_iff (x y : G → M) (γ : G → F) :
    (∀ g h, (γ (g*h),y (g*h)) = (γ g,y g) + R.oriented x g (γ h,y h)) ↔
      R.Cocy y ∧ R.Lift x y γ := by
  have H (g h : G) :
      γ (g*h) = γ g + (γ h + R.right x (y h) g) ↔
        d γ g h = R.cup x y g h := by
    change γ (g*h) = γ g + (γ h + R.cup x y g h) ↔ _
    rw [d,sub_add_eq_add_sub,sub_eq_iff_eq_add',eq_comm (a := γ h + γ g),
      ← eq_sub_iff_add_eq,CharTwo.sub_eq_add, add_comm (γ h) (γ g),add_assoc]
  simp only [Prod.mk_add_mk,oriented,Prod.mk.injEq,H]
  simp only [Cocy,Lift,funext_iff,forall_and, and_comm]

theorem fixed_iff (x : G → M) (p : F × M) :
    (∀ g, R.oriented x g p = p) ↔ p.2 ∈ R.invariants ∧ R.right x p.2 = 0 := by
  simp only [oriented,Prod.ext_iff,add_eq_left,forall_and]
  rw [and_comm]
  exact and_congr Iff.rfl (funext_iff.symm)

end Coeff

namespace Local
variable {I : Type*} (D : Local I)

/-- For admissible character spaces the connecting characters of all
invariant elements are admissible. -/
def Admissible : Prop := ∀ b : D.R.invariants, D.R.right D.x b.val ∈ D.H

def connectingMap (h : D.Admissible) : D.R.invariants →ₗ[F] D.H :=
  ((D.R.rightLinear D.x).comp D.R.invariants.subtype).codRestrict D.H h

theorem connecting_range (h : D.Admissible) : LinearMap.range (D.connectingMap h) = D.connecting := by
  ext t
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b.val,b.property,rfl⟩
  rintro ⟨b,hb,he⟩
  exact ⟨⟨b,hb⟩,Subtype.ext he⟩

abbrev Stabilizer := {p : F × D.M // ∀ g, D.R.oriented D.x g p = p}

def fixedEquiv (h : D.Admissible) :
    D.Stabilizer ≃ F × LinearMap.ker (D.connectingMap h) where
  toFun p :=
    let H := (D.R.fixed_iff _ _).mp p.property
    ⟨p.val.1, ⟨⟨p.val.2,H.1⟩,Subtype.ext H.2⟩⟩
  invFun p :=
    ⟨(p.1,p.2.val.val), (D.R.fixed_iff _ _).mpr ⟨p.2.val.property,
      congrArg Subtype.val (show D.connectingMap h p.2.val = 0 from p.2.property)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The order of the oriented stabilizer times the order of the connecting
image equals twice the projective stabilizer order. -/
theorem stabilizer_card (h : D.Admissible) :
    Nat.card D.Stabilizer * Nat.card D.connecting = 2 * Nat.card D.R.invariants := by
  rw [Nat.card_congr (D.fixedEquiv h),Nat.card_prod,
    Nat.card_eq_fintype_card (α := F),ZMod.card,mul_assoc,← D.connecting_range h]
  exact congrArg (2 * ·) (AddSubgroup.card_ker_mul_card_range (D.connectingMap h).toAddMonoidHom)

end Local
end Nilsson.Sign
end
