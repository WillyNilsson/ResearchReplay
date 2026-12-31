module

public import Nilsson.MomentSign
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Comparing the two four-torsion cochain calculations

We use a short exact sequence M → P → M with inclusion after
projection equal to multiplication by two, and twist the action on
P by the sign of a binary character. Starting with an untwisted
trivialization of the obstruction cup y, one obtains the twisted
trivialization by adding χ cup γ, where dγ = x cup y.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign

variable {G M P : Type*} [Group G] [AddCommGroup M] [Module F M] [AddCommGroup P]

structure Four (R : Coeff G M) (P : Type*) [AddCommGroup P] where
  act : G → P →+ P
  one : ∀ a, act 1 a = a
  mul : ∀ g h a, act (g*h) a = act g (act h a)
  inc : M →+ P
  proj : P →+ M
  inj : Function.Injective inc
  exactness : ∀ p, proj p = 0 ↔ ∃ m, inc m = p
  surj : Function.Surjective proj
  twice : ∀ p, inc (proj p) = p + p
  inc_act : ∀ g m, act g (inc m) = inc (R.act g m)
  proj_act : ∀ g p, proj (act g p) = R.act g (proj p)

def deriv (act : G → P → P) (f : G → P) (g h : G) :=
  act g (f h) - f (g*h) + f g

namespace Four

variable {R : Coeff G M} (T : Four R P)

def ordinary (g : G) (p : P) := T.act g p

def twisted (χ : G → F) (g : G) (p : P) :=
  if χ g = 0 then T.act g p else - T.act g p

theorem twist_formula (χ : G → F) (g : G) (p : P) :
    T.twisted χ g p = T.ordinary g p - T.inc (χ g • R.act g (T.proj p)) := by
  have hb : χ g = 0 ∨ χ g = 1 := (by decide : ∀ t : F, t = 0 ∨ t = 1) _
  unfold twisted ordinary
  rcases hb with h | h
  · simp [h]
  rw [h, one_smul, ← T.proj_act, T.twice]
  simp only [one_ne_zero,ite_false]
  abel

theorem deriv_twist {x : G → M} {f : G → P} (hf : ∀ g, T.proj (f g) = x g)
    (χ : G → F) (g h : G) :
    deriv (T.twisted χ) f g h =
      deriv T.ordinary f g h - T.inc (χ g • R.act g (x h)) := by
  rw [deriv,deriv,T.twist_formula,hf]
  abel

theorem difference_exists {x : G → M} {f u : G → P}
    (hf : ∀ g, T.proj (f g) = x g) (hu : ∀ g, T.proj (u g) = x g) :
    ∃ a : G → M, ∀ g, T.inc (a g) = u g - f g := by
  have H (g : G) : ∃ a, T.inc a = u g - f g :=
    (T.exactness _).mp (by rw [map_sub, hu, hf, sub_self])
  exact ⟨fun g => Classical.choose (H g), fun g => Classical.choose_spec (H g)⟩

theorem deriv_sub {a : G → M} {u f : G → P} (ha : ∀ g, T.inc (a g) = u g - f g)
    (g h : G) :
    T.inc (R.boundary a g h) = deriv T.ordinary u g h - deriv T.ordinary f g h := by
  simp only [Coeff.boundary,deriv,ordinary,map_add,map_sub,← T.inc_act,ha]
  abel

/-- Two local Kummer lifts with the same projection, the second for
the twisted action, give the differential dz = χ cup x. -/
theorem local_difference {χ : G → F} {x z : G → M} {u w : G → P}
    (hw : ∀ g, T.proj (w g) = x g)
    (hu₀ : ∀ g h, deriv T.ordinary u g h = 0)
    (hw₀ : ∀ g h, deriv (T.twisted χ) w g h = 0)
    (hz : ∀ g, T.inc (z g) = w g - u g) : R.Difference χ x z := by
  intro g h
  apply T.inj
  have H := hw₀ g h
  rw [T.deriv_twist hw, sub_eq_zero] at H
  rw [T.deriv_sub hz, hu₀, sub_zero, H]

/-- The correcting cochain equation used in the Cassels--Tate construction.
The lifted differential β is determined by f and the indicated action. -/
def Corrects (act : G → P → P) (f : G → P) (y : G → M) (κ : G → G → F) : Prop :=
  ∃ β : G → G → M, (∀ g h, T.inc (β g h) = deriv act f g h) ∧
    ∀ g h k, d₂ κ g h k = R.e (β g h) (R.act (g*h) (y k))

/-- The global correction for the twisted action is built explicitly
from the ordinary correction and an oriented lift. -/
theorem twist_correction {χ γ : G → F} {x y : G → M} {f : G → P} {κ : G → G → F}
    (hχ : Character χ) (hf : ∀ g, T.proj (f g) = x g)
    (hk : T.Corrects T.ordinary f y κ) (hγ : R.Lift x y γ) :
    T.Corrects (T.twisted χ) f y (κ + scalarCup χ γ) := by
  obtain ⟨β,hβ,hk⟩ := hk
  refine ⟨fun g h => β g h - χ g • R.act g (x h), ?_, ?_⟩
  · intro g h
    rw [map_sub,hβ,T.deriv_twist hf]
  intro g h k
  have hd : d₂ (κ + scalarCup χ γ) g h k = d₂ κ g h k + d₂ (scalarCup χ γ) g h k := by
    simp only [d₂,Pi.add_apply]
    ring
  rw [hd,hk,Coeff.scalar_boundary hχ,show d γ = _ from hγ,Coeff.cup,R.mul,
    map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,R.inv]
  ring


end Four
end Nilsson.Sign
end
