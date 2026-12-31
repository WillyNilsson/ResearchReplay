module

public import Nilsson.ShaAffineDiff
public import Nilsson.ShaAffineScalar

/-! Local normalization at a three-cycle. The cochain remaining
at a rational root is exactly the affine function evaluated there. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Action
open Module LinearMap

variable {E Γ : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]
  {M : Plane E} (A : Action Γ M) (x y z : Γ → E) (γ χ : Γ → F)

theorem normalized (a b : E) (hz : A.LocalLift x z χ) (hχ : Character χ) :
    A.localCup (A.replace y b) (A.translateLift z χ a)
      (A.adjust (A.replace x a) (origin y γ M a) b) χ =
    A.localCup y z γ χ + Boundary (A.correction (A.translateLift z χ a) b) := by
  rw [A.cup_adjust _ _ _ _ _ (A.lift_replace x z χ hz hχ a),A.cup_origin]

theorem fixed_iff (a : E) : (∀ g, A.roots x g a = a) ↔ A.replace x a = 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro g
  change A.ρ g a + x g = a ↔ x g + A.ρ g a - a = 0
  rw [sub_eq_zero,add_comm]

theorem root_character (hy : A.Cocycle y) (hγ : A.Gamma x y γ)
    (a : E) (ha : A.replace x a = 0) :
    Character (fun g => M.affine (γ g) (y g) a) := by
  intro g h
  have he := A.gamma_origin x y γ hy hγ a g h
  rw [ha,Pi.zero_apply,map_zero,LinearMap.zero_apply,add_zero] at he
  exact he

theorem at_root (a b : E) (ha : A.replace x a = 0) (hb : A.replace y b = 0)
    (hz : A.LocalLift x z χ) (hχ : Character χ) :
    A.localCup y z γ χ + Boundary (A.correction (A.translateLift z χ a) b) =
      fun g h => χ g * M.affine (γ h) (y h) a := by
  rw [← A.normalized x y z γ χ a b hz hχ,ha,hb]
  ext g h
  simp [localCup,adjust,origin,Plane.affine,ZModModule.neg_eq_self]

/-- If the linear part fixes no nonzero vector, the affine action
of that element of the Galois group has exactly one fixed point. -/
theorem unique_root (g : Γ) (h : ∀ t : E, A.ρ g t = t → t = 0) :
    ∃! a, A.roots x g a = a := by
  let L : E →ₗ[F] E := LinearMap.id - (A.ρ g).toLinearMap
  have hi : Function.Injective L := by
    refine ker_eq_bot.mp (eq_bot_iff.mpr fun t ht => ?_)
    exact (Submodule.mem_bot F).mpr (h t (sub_eq_zero.mp (mem_ker.mp ht)).symm)
  obtain ⟨a,ha⟩ := (Finite.surjective_of_injective hi) (x g)
  have he (t : E) : A.roots x g t = t ↔ L t = x g := by
    change A.ρ g t + x g = t ↔ t - A.ρ g t = x g
    rw [sub_eq_iff_eq_add,add_comm,eq_comm]
  exact ⟨a,(he a).mpr ha,fun t ht => hi (((he t).mp ht).trans ha.symm)⟩

end Nilsson.ShaBase.Action
end
