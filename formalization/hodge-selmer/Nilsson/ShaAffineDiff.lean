module

public import Nilsson.ShaAffineCup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The twist changes the differential of a four-torsion lift
by χ cup x, and shifts the correcting two-cochain by χ cup γ. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {E Γ L : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]
  [AddCommGroup L] {M : Plane E}

structure Four (A : Action Γ M) (L : Type*) [AddCommGroup L] where
  incl : E →+ L
  injective : Function.Injective incl
  proj : L →+ E
  twice : ∀ t : L, incl (proj t) = t + t
  R : Γ → L →+ L
  project : ∀ g t, proj (R g t) = A.ρ g (proj t)
  restrict : ∀ g z, R g (incl z) = incl (A.ρ g z)

namespace Four
variable {A : Action Γ M} (T : Four A L)

theorem neg_incl (x : E) : -T.incl x = T.incl x := by
  rw [← map_neg,ZModModule.neg_eq_self]

def twisted (χ : Γ → F) (g : Γ) (t : L) := if χ g = 0 then T.R g t else -T.R g t

theorem twist_formula (χ : Γ → F) (g : Γ) (t : L) :
    T.twisted χ g t = T.R g t + T.incl (χ g • A.ρ g (T.proj t)) := by
  unfold twisted
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) (χ g) with h|h
  · simp [h]
  rw [ite_eq_right (by rw [h]; exact one_ne_zero),h,one_smul,← T.project,
    ← T.neg_incl,T.twice]
  abel

def differential (f : Γ → L) (g h : Γ) := f g + T.R g (f h) - f (g*h)

def twistedDiff (χ : Γ → F) (f : Γ → L) (g h : Γ) :=
  f g + T.twisted χ g (f h) - f (g*h)

theorem change (x : Γ → E) (χ : Γ → F) (f : Γ → L)
    (hf : ∀ g, T.proj (f g) = x g) (g h : Γ) :
    T.twistedDiff χ f g h = T.differential f g h + T.incl (χ g • A.ρ g (x h)) := by
  unfold twistedDiff differential
  rw [T.twist_formula,hf]
  abel

theorem local_lift (x z : Γ → E) (χ : Γ → F) (f f' : Γ → L)
    (hf : ∀ g, T.proj (f' g) = x g)
    (hz : ∀ g, f' g = f g + T.incl (z g))
    (h : ∀ g k, T.differential f g k = 0)
    (h' : ∀ g k, T.twistedDiff χ f' g k = 0) : A.LocalLift x z χ := by
  intro g k
  have he := h' g k
  rw [T.change x χ f' hf] at he
  have hu := h g k
  unfold differential at he hu
  rw [hz,hz k,hz (g*k),map_add,T.restrict] at he
  apply T.injective
  rw [map_add,map_add]
  calc
    _ = T.incl (z (g*k)) +
      (f g + T.incl (z g) + (T.R g (f k) + T.incl (A.ρ g (z k))) -
        (f (g*k) + T.incl (z (g*k))) + T.incl (χ g • A.ρ g (x k))) := by rw [he,add_zero]
    _ = (f g + T.R g (f k) - f (g*k)) + (T.incl (z g) + T.incl (A.ρ g (z k)) + T.incl (χ g • A.ρ g (x k))) := by abel
    _ = _ := by rw [hu,zero_add]

end Four

def derivative (β : Γ → Γ → F) (g h k : Γ) :=
  β h k - β (g*h) k + β g (h*k) - β g h

namespace Action
variable (A : Action Γ M)

def Corrects (o : Γ → Γ → E) (y : Γ → E) (β : Γ → Γ → F) :=
  ∀ g h k, derivative β g h k = M.e (o g h) (A.ρ (g*h) (y k))

theorem global_correction (x y : Γ → E) (γ χ : Γ → F) (o : Γ → Γ → E)
    (β : Γ → Γ → F) (hγ : A.Gamma x y γ) (hχ : Character χ)
    (hβ : A.Corrects o y β) :
    A.Corrects (fun g h => o g h + χ g • A.ρ g (x h)) y
      (fun g h => β g h + χ g * γ h) := by
  intro g h k
  have he := hβ g h k
  unfold derivative at he ⊢
  dsimp only
  rw [hχ,hγ]
  simp only [A.comp,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    A.isometry,smul_eq_mul] at he ⊢
  linear_combination he

end Action
end Nilsson.ShaBase
end
