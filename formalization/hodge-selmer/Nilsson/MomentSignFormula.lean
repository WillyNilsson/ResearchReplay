module

public import Nilsson.MomentSignFour
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The pairing difference and its local sign

The two local representatives are closed. Their sum is precisely
the sign-test cochain. Linear invariants and finite sums preserve
this identity.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign

variable {G M P : Type*} [Group G] [AddCommGroup M] [Module F M] [AddCommGroup P]

def Coeff.term (R : Coeff G M) (a y : G → M) (κ : G → G → F) := R.cup a y + κ

def Closed (w : G → G → F) := ∀ g h k, d₂ w g h k = 0

namespace Four
variable {R : Coeff G M} (T : Four R P)

theorem ordinary_closed {f u : G → P} {κ : G → G → F} {a y : G → M}
    (hy : R.Cocy y) (hu : ∀ g h, deriv T.ordinary u g h = 0)
    (ha : ∀ g, T.inc (a g) = u g - f g) (hk : T.Corrects T.ordinary f y κ) :
    Closed (R.term a y κ) := by
  obtain ⟨β,hβ,hκ⟩ := hk
  intro g h k
  have he : R.boundary a g h = -β g h := by
    apply T.inj
    rw [T.deriv_sub ha,hu,zero_sub,map_neg,hβ]
  have H : d₂ (R.term a y κ) g h k = d₂ (R.cup a y) g h k + d₂ κ g h k := by
    simp only [Coeff.term,d₂,Pi.add_apply]
    ring
  rw [H,R.cup_boundary _ _ hy,he,hκ,map_neg,LinearMap.neg_apply,neg_add_cancel]

theorem term_eq {f u w : G → P} {κ : G → G → F} {a a' z y : G → M} {χ γ : G → F}
    (ha : ∀ g, T.inc (a g) = u g - f g)
    (ha' : ∀ g, T.inc (a' g) = w g - f g)
    (hz : ∀ g, T.inc (z g) = w g - u g) :
    R.term a' y (κ + scalarCup χ γ) + R.term a y κ = R.sign χ z y γ := by
  have he (g : G) : a' g = z g + a g := by
    apply T.inj
    rw [map_add,ha,ha',hz,sub_add_sub_cancel]
  funext g h
  simp only [Coeff.term,Coeff.sign,Coeff.cup,Pi.add_apply,he,map_add,LinearMap.add_apply]
  have H (x y z : F) : x + y + (κ g h + z) + (y + κ g h) = x + z := by
    rw [show x + y + (κ g h + z) + (y + κ g h) =
      x + z + (y+y) + (κ g h + κ g h) by ring, CharTwo.add_self_eq_zero,
      CharTwo.add_self_eq_zero, add_zero,add_zero]
  exact H _ _ _

/-- Cochain form of eq:basesign. Given local four-Kummer lifts u,w of
the same x, a common cochain f above x, the ordinary correction κ and
the oriented lift (γ,y), construct the differences and verify both
local calculations for the twist by χ. -/
theorem local_sign_formula {χ γ : G → F} {x y : G → M} {f u w : G → P}
    {κ : G → G → F} (hχ : Character χ) (hy : R.Cocy y) (hγ : R.Lift x y γ)
    (hf : ∀ g, T.proj (f g) = x g) (hu : ∀ g, T.proj (u g) = x g)
    (hw : ∀ g, T.proj (w g) = x g)
    (hu₀ : ∀ g h, deriv T.ordinary u g h = 0)
    (hw₀ : ∀ g h, deriv (T.twisted χ) w g h = 0)
    (hk : T.Corrects T.ordinary f y κ) :
    T.Corrects (T.twisted χ) f y (κ + scalarCup χ γ) ∧
    ∃ a a' z : G → M, (∀ g, T.inc (a g) = u g - f g) ∧
      (∀ g, T.inc (a' g) = w g - f g) ∧ (∀ g, T.inc (z g) = w g - u g) ∧
      R.Difference χ x z ∧ Closed (R.term a y κ) ∧ Closed (R.term a' y (κ + scalarCup χ γ)) ∧
      R.term a' y (κ + scalarCup χ γ) + R.term a y κ = R.sign χ z y γ := by
  obtain ⟨a,ha⟩ := T.difference_exists hf hu
  obtain ⟨a',ha'⟩ := T.difference_exists hf hw
  obtain ⟨z,hz⟩ := T.difference_exists hu hw
  have hd := T.local_difference hw hu₀ hw₀ hz
  have ho := T.ordinary_closed hy hu₀ ha hk
  have he : R.term a' y (κ + scalarCup χ γ) + R.term a y κ = R.sign χ z y γ :=
    T.term_eq ha ha' hz
  refine ⟨T.twist_correction hχ hf hk hγ,a,a',z,ha,ha',hz,hd,ho,?_,he⟩
  intro g h k
  have H := R.closed hχ hy hd hγ g h k
  rw [← he] at H
  have he' : d₂ (R.term a' y (κ + scalarCup χ γ) + R.term a y κ) g h k =
      d₂ (R.term a' y (κ + scalarCup χ γ)) g h k + d₂ (R.term a y κ) g h k := by
    simp only [d₂,Pi.add_apply]
    abel
  rwa [he',ho g h k,add_zero] at H

end Four

end Nilsson.Sign
end
