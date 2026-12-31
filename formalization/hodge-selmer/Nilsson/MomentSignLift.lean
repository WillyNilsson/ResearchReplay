module

public import Nilsson.MomentSign
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# Oriented local lifts over a fixed cocycle y

Fix one scalar correction γ and a finite space H of admissible
characters. The other corrections are γ + λ. An invariant b in M
acts by changing γ by x cup b, so lift classes are a quotient by
the actual connecting image. The sign descends to these classes.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign

variable {G M : Type*} [Group G] [AddCommGroup M] [Module F M]

namespace Coeff
variable (R : Coeff G M)

def invariants : Submodule F M where
  carrier := {b | ∀ g, R.act g b = b}
  zero_mem' := fun g => map_zero _
  add_mem' := by
    intro a b ha hb g
    rw [map_add, ha g, hb g]
  smul_mem' := by
    intro c b hb g
    rw [map_smul,hb g]

def rightLinear (x : G → M) : M →ₗ[F] (G → F) where
  toFun := R.right x
  map_add' := by intro a b; funext g; simp [right]
  map_smul' := by intro c b; funext g; simp [right]

end Coeff

/-- One local sign calculation. The map inv is any linear extension
of the invariant of scalar two-cocycles killing coboundaries. -/
structure Local (I : Type*) where
  G : Type*
  M : Type*
  [grp : Group G]
  [add : AddCommGroup M]
  [mod : Module F M]
  R : Coeff G M
  H : Submodule F (G → F)
  [fin : Finite H]
  characters : ∀ t : H, Character t.val
  x : G → M
  y : G → M
  γ : G → F
  hx : R.Cocy x
  hy : R.Cocy y
  lift : R.Lift x y γ
  χ : I → H
  z : I → G → M
  diffs : ∀ i, R.Difference (χ i).val x (z i)
  inv : (G → G → F) →ₗ[F] F
  kills : ∀ a, inv (d a) = 0

attribute [instance] Local.grp Local.add Local.mod Local.fin

namespace Local
variable {I : Type*} (D : Local I)

/-- Connecting image inside the admissible scalar character space. -/
def connecting : Submodule F D.H :=
  (D.R.invariants.map (D.R.rightLinear D.x)).comap D.H.subtype

abbrev Classes := D.H ⧸ D.connecting

def pairing : D.H →ₗ[F] D.H →ₗ[F] F where
  toFun t :=
    { toFun := fun u => D.inv (scalarCup t.val u.val)
      map_add' := by
        intro a b
        rw [← map_add]
        congr 1
        funext g h
        simp [scalarCup,mul_add]
      map_smul' := by
        intro c b
        rw [← map_smul]
        congr 1
        funext g h
        simp [scalarCup,mul_left_comm] }
  map_add' := by
    intro a b
    ext z
    change D.inv (scalarCup _ _) = D.inv (scalarCup _ _) + D.inv (scalarCup _ _)
    rw [← map_add]
    congr 1
    funext g h
    simp [scalarCup,add_mul]
  map_smul' := by
    intro c b
    ext z
    change D.inv (scalarCup _ _) = c • D.inv (scalarCup _ _)
    rw [← map_smul]
    congr 1
    funext g h
    simp [scalarCup,mul_assoc]

def test (γ : D.G → F) (i : I) := D.inv (D.R.sign (D.χ i).val (D.z i) D.y γ)

/-- The literal local invariant is unchanged by a connecting character. -/
theorem connected (a : D.H) (ha : a ∈ D.connecting) (γ : D.G → F) (i : I) :
    D.test (γ - a.val) i = D.test γ i := by
  obtain ⟨b,hb,he⟩ := (show a.val ∈ D.R.invariants.map (D.R.rightLinear D.x) from ha)
  have he' : D.R.right D.x b = a.val := he
  have hd : D.R.delta b = 0 := by
    funext g
    exact sub_eq_zero.mpr (hb g)
  have H := D.R.second_sign (D.diffs i) γ D.y b
  rw [hd,add_zero,he'] at H
  rw [test,test,H,map_sub,D.kills,sub_zero]

theorem test_eq {a b : D.H} (h : a - b ∈ D.connecting) (i : I) :
    D.test (D.γ + a.val) i = D.test (D.γ + b.val) i := by
  have H := D.connected (a-b) h (D.γ + a.val) i
  rw [Submodule.coe_sub,sub_sub_eq_add_sub,add_right_comm,add_sub_cancel_right] at H
  exact H.symm



def bit (w : D.Classes) : I → F :=
  D.test (D.γ + (Classical.choose (D.connecting.mkQ_surjective w)).val)

theorem bit_mk (a : D.H) (i : I) :
    D.bit (D.connecting.mkQ a) i = D.test (D.γ + a.val) i := by
  apply D.test_eq
  exact (Submodule.Quotient.eq D.connecting).mp
    (Classical.choose_spec (D.connecting.mkQ_surjective (D.connecting.mkQ a)))

def move (a : D.H) : Equiv.Perm D.Classes := Equiv.addRight (D.connecting.mkQ a)

theorem translate (a : D.H) (w : D.Classes) (i : I) :
    D.bit (D.move a w) i = D.bit w i + D.pairing (D.χ i) a := by
  obtain ⟨b,rfl⟩ := D.connecting.mkQ_surjective w
  change D.bit (D.connecting.mkQ b + D.connecting.mkQ a) i = _
  rw [← map_add, D.bit_mk,D.bit_mk,Submodule.coe_add,← add_assoc,
    test,test,D.R.shift_scalar,map_add]
  rfl

theorem lift_card :
    Nat.card D.Classes * Nat.card D.connecting = Nat.card D.H := by
  exact (D.connecting.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup).symm

end Local
end Nilsson.Sign
end
