module

public import Nilsson.ShaAffineAction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! Exact identification of the kernel on first cohomology modulo
constants at the cocycle level, before arithmetic descent. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {E Γ : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]

theorem slope_point (b : F) (x : E) :
    slope (fun t => if t = x then b else 0) = b • x := by
  simp [slope,ite_smul]

namespace Plane
variable (M : Plane E)

include M in
theorem functions_onto (b : F) (z : E) :
    ∃ f : E → F, (∑ t, f t) = b ∧ slope f = z := by
  let d : E → F := fun t => if t = 0 then b else 0
  refine ⟨M.affine 0 z + d,?_,?_⟩
  · simp [Pi.add_apply,sum_add_distrib,M.sum_affine,d]
  rw [slope_add,M.slope_affine]
  simp [d,slope_point]

end Plane

namespace Action
variable {M : Plane E} (A : Action Γ M)

theorem scalar_iff (x y : Γ → E) (γ : Γ → F) :
    A.ScalarClass x y γ ↔ A.Dependent x y := by
  refine ⟨A.scalar_dependent x y γ,?_⟩
  rintro ⟨z,b,hz⟩
  obtain ⟨f,hf,hs⟩ := M.functions_onto b z
  let d (g : Γ) := (f + A.act x g f) 0
  refine ⟨f,fun g => γ g - d g,fun g => ?_⟩
  have he : ∑ t, (f + A.act x g f) t = 0 := by
    simp only [Pi.add_apply,sum_add_distrib,A.sum_act]
    exact (show ∀ a : F, a+a = 0 by decide) _
  have hh : f + A.act x g f = M.affine (d g) (y g) := by
    have hr := M.recover _ he
    rw [slope_add,A.slope_act,hs,hf,← add_assoc,← hz] at hr
    exact hr
  rw [hh]
  ext t
  simp only [Plane.affine,Pi.add_apply]
  abel

theorem scalar_character (x y : Γ → E) (γ : Γ → F)
    (hx : A.Cocycle x) (hy : A.Cocycle y) (hγ : A.Gamma x y γ)
    (f : E → F) (c : Γ → F)
    (hc : ∀ g, M.affine (γ g) (y g) = f + A.act x g f + fun _ => c g)
    (g h : Γ) : c (g*h) = c g + c h := by
  have ha := A.affine_cocycle x y γ hy hγ g h
  rw [hc,hc g,hc h] at ha
  have he := congrFun ha (A.roots x (g*h) 0)
  rw [Pi.add_apply,Pi.add_apply,act,Function.comp_apply,Equiv.symm_apply_apply,
    A.roots_mul x hx] at he
  simp only [Pi.add_apply,act,Function.comp_apply,Equiv.symm_apply_apply] at he
  have hz : ∀ a : F, a+a=0 := by decide
  linear_combination he + hz (f (A.roots x h 0))

/-- The connecting class of the sum-one root function is x. -/
theorem point_connecting (x : Γ → E) (g : Γ) :
    let δ : E → F := fun t => if t = 0 then 1 else 0
    slope (δ + A.act x g δ) = x g := by
  dsimp only
  rw [slope_add,A.slope_act,slope_point]
  simp

end Action
end Nilsson.ShaBase
end
