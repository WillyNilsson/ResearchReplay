module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The local two-cochain of the sign test

Section 8 of the number-fields manuscript, Lemma fairbits, equation
eq:basesign. We use inhomogeneous cochains and the Weil pairing.
Subtraction and addition coincide in the binary scalar group.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign

abbrev F := ZMod 2

variable {G M : Type*} [Group G] [AddCommGroup M] [Module F M]

/-- A G-module with invariant bilinear pairing. -/
structure Coeff (G M : Type*) [Group G] [AddCommGroup M] [Module F M] where
  act : G → M →ₗ[F] M
  one : ∀ a, act 1 a = a
  mul : ∀ g h a, act (g*h) a = act g (act h a)
  e : M →ₗ[F] M →ₗ[F] F
  inv : ∀ g a b, e (act g a) (act g b) = e a b

def Character (χ : G → F) := ∀ g h, χ (g*h) = χ g + χ h

def d (γ : G → F) (g h : G) := γ h - γ (g*h) + γ g

def d₂ (w : G → G → F) (g h k : G) :=
  w h k - w (g*h) k + w g (h*k) - w g h

def scalarCup (χ γ : G → F) (g h : G) := χ g * γ h

namespace Coeff
variable (R : Coeff G M)

def delta (a : M) (g : G) := R.act g a - a
def boundary (x : G → M) (g h : G) := R.act g (x h) - x (g*h) + x g

def Cocy (x : G → M) : Prop := ∀ g h, x (g*h) = x g + R.act g (x h)

def cup (x y : G → M) (g h : G) := R.e (x g) (R.act g (y h))

def left (a : M) (y : G → M) (g : G) := R.e a (y g)
def right (x : G → M) (b : M) (g : G) := R.e (x g) (R.act g b)
def twist (χ : G → F) (a : M) (g : G) := χ g • R.act g a

/-- Scalar correction for an oriented lift (γ,y) on the x-torsor. -/
def Lift (x y : G → M) (γ : G → F) : Prop := d γ = R.cup x y

/-- The difference z of the four-Kummer lifts has this differential. -/
def Difference (χ : G → F) (x z : G → M) : Prop :=
  ∀ g h, R.boundary z g h = χ g • R.act g (x h)

/-- The plus sign is the minus sign of eq:basesign over F₂. -/
def sign (χ : G → F) (z y : G → M) (γ : G → F) :=
  R.cup z y + scalarCup χ γ

theorem cup_boundary (z y : G → M) (hy : R.Cocy y) (g h k : G) :
    d₂ (R.cup z y) g h k = R.e (R.boundary z g h) (R.act (g*h) (y k)) := by
  simp only [d₂,cup,boundary,hy h k,R.mul,map_add,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply,R.inv]
  ring

theorem scalar_boundary {χ : G → F} (hχ : Character χ) (γ : G → F) (g h k : G) :
    d₂ (scalarCup χ γ) g h k = -(χ g * d γ h k) := by
  simp only [d₂,scalarCup,d,hχ g h]
  ring

theorem closed {χ γ : G → F} {x y z : G → M} (hχ : Character χ)
    (hy : R.Cocy y) (hz : R.Difference χ x z) (hγ : R.Lift x y γ) (g h k : G) :
    d₂ (R.sign χ z y γ) g h k = 0 := by
  have hd : d₂ (R.sign χ z y γ) g h k =
      d₂ (R.cup z y) g h k + d₂ (scalarCup χ γ) g h k := by
    simp only [d₂,sign,Pi.add_apply]
    ring
  rw [hd,R.cup_boundary z y hy,scalar_boundary hχ,hz,R.mul,map_smul,
    LinearMap.smul_apply,R.inv,smul_eq_mul,show d γ = _ from hγ,cup]
  ring

theorem shift_scalar (χ : G → F) (γ lam : G → F) (z y : G → M) :
    R.sign χ z y (γ + lam) = R.sign χ z y γ + scalarCup χ lam := by
  funext g h
  simp only [sign,scalarCup,Pi.add_apply]
  ring

theorem shift_lift {γ : G → F} {x y : G → M} (hγ : R.Lift x y γ)
    {lam : G → F} (hlam : Character lam) : R.Lift x y (γ + lam) := by
  unfold Lift
  rw [← show d γ = _ from hγ]
  funext g h
  simp only [d,Pi.add_apply,hlam g h]
  ring


theorem coboundary {x : G → M} (hx : R.Cocy x) (a : M) : R.Cocy (x + R.delta a) := by
  intro g h
  simp only [Pi.add_apply,delta,R.mul,hx g h,map_add,map_sub]
  abel

theorem origin_lift {γ : G → F} {x y : G → M} (hγ : R.Lift x y γ)
    (hy : R.Cocy y) (a : M) : R.Lift (x + R.delta a) y (γ + R.left a y) := by
  funext g h
  have H := congrFun (congrFun (show d γ = _ from hγ) g) h
  simp only [d,cup] at H
  simp only [d,cup,left,delta,Pi.add_apply,hy g h,map_add,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply,R.inv]
  linear_combination H

theorem origin_difference {χ : G → F} {x z : G → M} (hχ : Character χ)
    (hz : R.Difference χ x z) (a : M) :
    R.Difference χ (x + R.delta a) (z - R.twist χ a) := by
  intro g h
  have H := hz g h
  unfold boundary at H
  simp only [boundary,delta,twist,Pi.sub_apply,Pi.add_apply,hχ g h,R.mul,map_sub,map_add,
    map_smul,add_smul,smul_add,smul_sub]
  rw [← H]
  abel

/-- On changing the torsor origin, the changes of z and γ cancel exactly. -/
theorem origin_sign (χ γ : G → F) (z y : G → M) (a : M) :
    R.sign χ (z - R.twist χ a) y (γ + R.left a y) = R.sign χ z y γ := by
  funext g h
  simp only [sign,scalarCup,cup,twist,left,Pi.sub_apply,Pi.add_apply,map_sub,map_smul,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,R.inv]
  ring

theorem second_lift {γ : G → F} {x y : G → M} (hγ : R.Lift x y γ)
    (hx : R.Cocy x) (b : M) : R.Lift x (y + R.delta b) (γ - R.right x b) := by
  funext g h
  have H := congrFun (congrFun (show d γ = _ from hγ) g) h
  simp only [d,cup] at H
  simp only [d,cup,right,delta,Pi.add_apply,Pi.sub_apply,hx g h,R.mul,map_add,map_sub,
    LinearMap.add_apply,R.inv]
  linear_combination H

/-- Changing the representative of y changes the local expression by an
actual two-coboundary, with explicit primitive z cup b. -/
theorem second_sign {χ : G → F} {x z : G → M} (hz : R.Difference χ x z)
    (γ : G → F) (y : G → M) (b : M) :
    R.sign χ z (y + R.delta b) (γ - R.right x b) =
      R.sign χ z y γ - d (R.right z b) := by
  funext g h
  have H := congrArg (fun w => R.e w (R.act (g*h) b)) (hz g h)
  simp only [boundary,R.mul,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,R.inv] at H
  simp only [sign,scalarCup,d,cup,right,delta,Pi.add_apply,Pi.sub_apply,R.mul,map_add,map_sub]
  linear_combination H

theorem shift_kummer (χ γ : G → F) (z y w : G → M) :
    R.sign χ (z + w) y γ = R.sign χ z y γ + R.cup w y := by
  funext g h
  simp only [sign,cup,Pi.add_apply,map_add,LinearMap.add_apply]
  ring

end Coeff
end Nilsson.Sign
end
