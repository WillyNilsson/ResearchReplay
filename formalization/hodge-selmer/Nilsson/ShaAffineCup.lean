module

public import Nilsson.ShaAffineAction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! Local cochain identities in the verification of eq:ctlocal.
All cocycles are inhomogeneous, with the binary Weil pairing. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {E Γ : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]

def Character (χ : Γ → F) := ∀ g h, χ (g*h) = χ g + χ h

def Boundary (c : Γ → F) (g h : Γ) := c (g*h) - c g - c h

def Closed (u : Γ → Γ → F) := ∀ g h k, u g h + u (g*h) k = u g (h*k) + u h k

namespace Action
variable {M : Plane E} (A : Action Γ M)
  (x y z : Γ → E) (γ χ : Γ → F)

def LocalLift : Prop := ∀ g h, z (g*h) = z g + A.ρ g (z h) + χ g • A.ρ g (x h)

def localCup (g h : Γ) := M.e (z g) (A.ρ g (y h)) - χ g * γ h

theorem closed (hy : A.Cocycle y) (hγ : A.Gamma x y γ) (hχ : Character χ)
    (hz : A.LocalLift x z χ) : Closed (A.localCup y z γ χ) := by
  intro g h k
  unfold localCup
  rw [hz,hy,hγ,hχ]
  simp only [A.comp,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    A.isometry,smul_eq_mul]
  have h2 : (2:F) = 0 := by decide
  linear_combination χ g * M.e (x h) (A.ρ h (y k)) * h2

def replace (a : E) (g : Γ) := x g + A.ρ g a - a
def origin (M : Plane E) (a : E) (g : Γ) := γ g + M.e a (y g)
def adjust (b : E) (g : Γ) := γ g + M.e (x g) (A.ρ g b)
def translateLift (a : E) (g : Γ) := z g + χ g • A.ρ g a
def correction (b : E) (g : Γ) := M.e (z g) (A.ρ g b)

theorem cocycle_replace (hx : A.Cocycle x) (a : E) : A.Cocycle (A.replace x a) := by
  intro g h
  unfold replace
  rw [hx,A.comp,map_sub,map_add]
  abel

theorem gamma_origin (hy : A.Cocycle y) (hγ : A.Gamma x y γ) (a : E) :
    A.Gamma (A.replace x a) y (origin y γ M a) := by
  intro g h
  unfold replace origin
  rw [hγ,hy]
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,A.isometry]
  have h2 : (2:F) = 0 := by decide
  linear_combination (M.e a (A.ρ g (y h)) - M.e a (y h)) * h2

theorem gamma_adjust (hx : A.Cocycle x) (hγ : A.Gamma x y γ) (b : E) :
    A.Gamma x (A.replace y b) (A.adjust x γ b) := by
  intro g h
  unfold replace adjust
  rw [hγ,hx]
  simp only [A.comp,map_add,map_sub,LinearMap.add_apply,A.isometry]
  ring

theorem lift_replace (hz : A.LocalLift x z χ) (hχ : Character χ) (a : E) :
    A.LocalLift (A.replace x a) (A.translateLift z χ a) χ := by
  intro g h
  unfold replace translateLift
  rw [hz,hχ]
  simp only [A.comp,map_add,map_sub,map_smul,add_smul,smul_add,smul_sub]
  abel

theorem cup_origin (a : E) :
    A.localCup y (A.translateLift z χ a) (origin y γ M a) χ =
      A.localCup y z γ χ := by
  ext g h
  simp only [localCup,translateLift,origin,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,A.isometry,smul_eq_mul]
  ring

theorem cup_adjust (hz : A.LocalLift x z χ) (b : E) :
    A.localCup (A.replace y b) z (A.adjust x γ b) χ =
      A.localCup y z γ χ + Boundary (A.correction z b) := by
  ext g h
  simp only [localCup,replace,adjust,Boundary,correction,Pi.add_apply,hz g h,A.comp,map_add,
    map_sub,map_smul,LinearMap.add_apply,LinearMap.smul_apply,A.isometry,smul_eq_mul]
  have h2 : (2:F) = 0 := by decide
  linear_combination -χ g * M.e (x h) (A.ρ h b) * h2

end Action
end Nilsson.ShaBase
end
