module

public import Nilsson.ShaAffinePlane
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Affine Galois action on the four roots, the lift of y by a
cochain γ, and the obstruction to triviality modulo constants. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {E Γ : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]

theorem slope_add (f g : E → F) : slope (f+g) = slope f + slope g := by
  simp only [slope,Pi.add_apply,add_smul,sum_add_distrib]

structure Action (Γ : Type*) [Group Γ] (M : Plane E) where
  ρ : Γ → E ≃ₗ[F] E
  comp : ∀ g h t, ρ (g*h) t = ρ g (ρ h t)
  isometry : ∀ g t u, M.e (ρ g t) (ρ g u) = M.e t u

namespace Action
variable {M : Plane E} (A : Action Γ M)

def Cocycle (x : Γ → E) := ∀ g h, x (g*h) = x g + A.ρ g (x h)

def Gamma (x y : Γ → E) (γ : Γ → F) :=
  ∀ g h, γ (g*h) = γ g + γ h + M.e (x g) (A.ρ g (y h))

def roots (x : Γ → E) (g : Γ) : E ≃ E := (A.ρ g).toEquiv.trans (Equiv.addRight (x g))

theorem roots_mul (x : Γ → E) (hx : A.Cocycle x) (g h : Γ) (t : E) :
    A.roots x (g*h) t = A.roots x g (A.roots x h t) := by
  change A.ρ (g*h) t + x (g*h) = A.ρ g (A.ρ h t + x h) + x g
  rw [A.comp,hx,map_add,add_comm (x g),add_assoc]

def act (x : Γ → E) (g : Γ) (f : E → F) := f ∘ (A.roots x g).symm

theorem sum_act (x : Γ → E) (g : Γ) (f : E → F) :
    ∑ t, A.act x g f t = ∑ t, f t :=
  Equiv.sum_comp (A.roots x g).symm f

theorem slope_act (x : Γ → E) (g : Γ) (f : E → F) :
    slope (A.act x g f) = A.ρ g (slope f) + (∑ t, f t) • x g := by
  unfold slope
  rw [← Equiv.sum_comp (A.roots x g) (fun u => A.act x g f u • u)]
  simp only [act,Function.comp_apply,Equiv.symm_apply_apply]
  change ∑ t, f t • (A.ρ g t + x g) = _
  rw [map_sum,sum_smul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [map_smul,smul_add]

/-- Pullback convention for the cochain in functions on the four roots. -/
theorem affine_cocycle (x y : Γ → E) (γ : Γ → F) (hy : A.Cocycle y) (hγ : A.Gamma x y γ)
    (g h : Γ) :
    M.affine (γ (g*h)) (y (g*h)) =
      M.affine (γ g) (y g) + A.act x g (M.affine (γ h) (y h)) := by
  ext u
  obtain ⟨t,rfl⟩ := (A.roots x g).surjective u
  rw [Pi.add_apply,act,Function.comp_apply,Equiv.symm_apply_apply,hy,hγ]
  change M.affine _ _ (A.ρ g t + x g) = M.affine _ _ (A.ρ g t + x g) + _
  simp only [Plane.affine,map_add,LinearMap.add_apply,A.isometry]
  have hz : ∀ a : F, a+a=0 := by decide
  linear_combination hz (M.e (x g) (A.ρ g (y h)))

def ScalarClass (x y : Γ → E) (γ : Γ → F) :=
  ∃ (f : E → F) (c : Γ → F), ∀ g,
    M.affine (γ g) (y g) = f + A.act x g f + fun _ => c g

def Dependent (x y : Γ → E) :=
  ∃ (z : E) (b : F), ∀ g, y g = z + A.ρ g z + b • x g

theorem scalar_dependent (x y : Γ → E) (γ : Γ → F) (h : A.ScalarClass x y γ) :
    A.Dependent x y := by
  obtain ⟨f,c,hc⟩ := h
  refine ⟨slope f,∑ t, f t,fun g => ?_⟩
  have he : (fun _ : E => c g) = M.affine (c g) 0 := by ext t; simp [Plane.affine]
  have hh := congrArg slope (hc g)
  rw [M.slope_affine,slope_add,slope_add,A.slope_act,he,M.slope_affine,add_zero,← add_assoc] at hh
  exact hh

end Action
end Nilsson.ShaBase
end
