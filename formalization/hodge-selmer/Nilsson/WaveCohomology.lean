module

public import Nilsson.WaveHarmonic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! The quotient by boundaries and its canonical harmonic section.
The projection on all cochains also gives a convenient way to descend
the full grading, without a choice of homogeneous bases. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def boundaries (D : End ℝ V) := (range D).comap (ker D).subtype
abbrev Cohomology (D : End ℝ V) := (ker D) ⧸ (boundaries D)
def cls (D : End ℝ V) : ker D →ₗ[ℝ] Cohomology D := (boundaries D).mkQ

theorem cls_surj (D : End ℝ V) : Function.Surjective (cls D) :=
  (boundaries D).mkQ_surjective

theorem cls_eq {D : End ℝ V} {x y : ker D} :
    cls D x = cls D y ↔ ∃ z, D z = (x:V) - (y:V) :=
  Submodule.Quotient.eq _

namespace HodgeData
variable [FiniteDimensional ℝ V] {q : Pairing V} {D A : End ℝ V}
variable (h : HodgeData q D A)
include h

theorem compl : IsCompl (ker (lap D A)) (range (lap D A)) := by
  have dj : Disjoint (ker (lap D A)) (range (lap D A)) := by
    rw [Submodule.disjoint_def]
    rintro u hu ⟨v,rfl⟩
    apply h.zero_norm
    rw [h.selfAdjoint,mem_ker.mp hu,map_zero]
  have sp := Submodule.eq_top_of_disjoint _ _
    (lap D A).finrank_range_add_finrank_ker.ge dj.symm
  exact ⟨dj,codisjoint_iff.mpr ((sup_comm _ _).trans sp)⟩

def project : End ℝ V := (ker (lap D A)).projection _ h.compl

theorem fixes {x : V} (hx : lap D A x = 0) : h.project x = x :=
  Submodule.projection_apply_of_mem_left _ (mem_ker.mpr hx)

theorem kills (x : V) : h.project (lap D A x) = 0 :=
  Submodule.projection_apply_of_mem_right _ (mem_range_self _ x)

theorem proj_har (x : V) : lap D A (h.project x) = 0 :=
  mem_ker.mp (Submodule.projection_apply_mem h.compl x)

theorem proj_cyc (x : V) : D (h.project x) = 0 := (h.harmonic.mp (h.proj_har x)).1

theorem proj_mem (U : Submodule ℝ V) (inv : ∀ x ∈ U, lap D A x ∈ U)
    {x : V} (hx : x ∈ U) : h.project x ∈ U := by
  obtain ⟨z,hz,hk,y,_,rfl⟩ := h.split U inv x hx
  rwa [map_add,h.fixes hk,h.kills,add_zero]

theorem proj_diff (x : V) (hx : D x = 0) : ∃ v, D v = x - h.project x := by
  obtain ⟨z,_,hk,y,_,e⟩ := h.split ⊤ (fun _ _ => trivial) x trivial
  have ha := h.exact_remainder hx hk e
  have he : h.project x = z := by rw [← e,map_add,h.fixes hk,h.kills,add_zero]
  exact ⟨A y,by rw [he,← ha,add_sub_cancel_left]⟩

theorem proj_boundary (y : V) : h.project (D y) = 0 := by
  have sq : D (D y) = 0 := by rw [← mul_apply_eq_comp,h.square,LinearMap.zero_apply]
  obtain ⟨z,hz⟩ := h.proj_diff _ sq
  apply h.bdry (h.proj_har _) (y := y-z)
  rw [map_sub,hz,sub_sub_cancel]

def rep : Cohomology D →ₗ[ℝ] V :=
  (boundaries D).liftQ (h.project ∘ₗ (ker D).subtype) (by
    intro x hx
    obtain ⟨y,hy⟩ := (show (x:V) ∈ range D from hx)
    change h.project x = 0
    rw [← hy,h.proj_boundary])

theorem rep_cls (x : ker D) : h.rep (cls D x) = h.project x := rfl

theorem rep_har (c : Cohomology D) : lap D A (h.rep c) = 0 := by
  obtain ⟨x,rfl⟩ := cls_surj D c
  exact h.proj_har x

theorem rep_cyc (c : Cohomology D) : D (h.rep c) = 0 := (h.harmonic.mp (h.rep_har c)).1

def send : V →ₗ[ℝ] Cohomology D := cls D ∘ₗ h.project.codRestrict _ h.proj_cyc

theorem send_rep (x : Cohomology D) : h.send (h.rep x) = x := by
  obtain ⟨u,rfl⟩ := cls_surj D x
  symm
  apply cls_eq.mpr
  change ∃ v, D v = (u:V) - h.project (h.project u)
  rw [h.fixes (h.proj_har _)]
  exact h.proj_diff _ u.2

theorem rep_send (x : V) : h.rep (h.send x) = h.project x :=
  h.fixes (h.proj_har x)

theorem rep_inj : Function.Injective h.rep :=
  (show Function.LeftInverse h.send h.rep from h.send_rep).injective

theorem send_surj : Function.Surjective h.send := fun c => ⟨_,h.send_rep c⟩

theorem send_cyc (x : V) (hx : D x = 0) : h.send x = cls D ⟨x,hx⟩ := by
  apply h.rep_inj
  exact h.rep_send x

/-- The harmonic subspace maps isomorphically to the actual quotient. -/
def iso : ker (lap D A) ≃ₗ[ℝ] Cohomology D :=
  { h.send ∘ₗ (ker (lap D A)).subtype with
    invFun := fun c => ⟨h.rep c,h.rep_har c⟩
    left_inv := fun u => Subtype.ext ((h.rep_send u).trans (h.fixes u.2))
    right_inv := h.send_rep }

end HodgeData
end Nilsson.Wave
