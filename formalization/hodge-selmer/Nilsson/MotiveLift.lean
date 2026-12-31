module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Nilsson.ProjectorLift

/-! Lifting split injections and idempotents in a preadditive category.
The correction retains the output-side map and hence its support. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (H : C ⥤ D) [H.Additive] {M P : C}

def action (M : C) : End M →+* End (H.obj M) where
  toFun x := .of (H.map x.asHom)
  map_one' := End.ext (H.map_id _)
  map_zero' := End.ext (H.map_zero _ _)
  map_add' x y := End.ext (H.map_add (f := x.asHom) (g := y.asHom))
  map_mul' x y := End.ext (H.map_comp y.asHom x.asHom)

/-- The single-endomorphism form of the nilpotence input. -/
def NilKernel (M : C) : Prop :=
  ∀ x : End M, action H M x = 0 → IsNilpotent x

theorem unit (nil : NilKernel H M) (x : End M) (hx : action H M x = 1) :
    IsUnit x := by
  have he := nil (1-x) (by rw [map_sub,map_one,hx,sub_self])
  simpa only [sub_sub_cancel] using he.isUnit_one_sub

/-- A split injection after realization lifts to a split injection in C. -/
theorem split [H.Full] (nil : NilKernel H M) (u : H.obj M ⟶ H.obj P)
    (v : H.obj P ⟶ H.obj M) (e : u ≫ v = 𝟙 _) :
    ∃ (a : M ⟶ P) (b : P ⟶ M), H.map a = u ∧ a ≫ b = 𝟙 _ := by
  let a := H.preimage u
  let b := H.preimage v
  let x : End M := .of (a ≫ b)
  have he : action H M x = 1 := End.ext (by
    change H.map (a ≫ b) = 𝟙 _
    rw [H.map_comp,H.map_preimage,H.map_preimage,e])
  obtain ⟨w,hw⟩ := unit H nil x he
  refine ⟨a,b ≫ (↑w⁻¹ : End M).asHom,H.map_preimage u,?_⟩
  rw [← Category.assoc]
  change ((↑w⁻¹ : End M)*x).asHom = _
  rw [← hw,Units.inv_mul,End.one_asHom]

/-- Lift an idempotent while preserving both available factorizations. -/
theorem lift (nil : NilKernel H M) (x : End M)
    (hx : IsIdempotentElem (action H M x)) :
    ∃ p : End M, IsIdempotentElem p ∧ action H M p = action H M x ∧
      (∃ a, p = x*a) ∧ (∃ b, p = b*x) := by
  obtain ⟨n,h⟩ := nil (x*x-x) (by rw [map_sub,map_mul,hx.eq,sub_self])
  exact ⟨_,Projector.idempotent x n h,Projector.mapped (action H M) x n hx,
    Projector.factor_right x n,Projector.factor_left x n⟩

/-- Output-side support of the given realization factorization survives
the idempotent correction. -/
theorem supported [H.Full] (nil : NilKernel H M) (u : H.obj M ⟶ H.obj P)
    (b : P ⟶ M) (e : IsIdempotentElem (End.of (u ≫ H.map b))) :
    ∃ a : M ⟶ P, IsIdempotentElem (End.of (a ≫ b)) ∧ H.map (a ≫ b) = u ≫ H.map b := by
  let x : End M := .of (H.preimage u ≫ b)
  have he : action H M x = End.of (u ≫ H.map b) := End.ext (by
    change H.map (H.preimage u ≫ b) = _
    rw [H.map_comp,H.map_preimage])
  obtain ⟨p,hp,hm,⟨a,rfl⟩,_⟩ := lift H nil x (he.symm ▸ e)
  refine ⟨a.asHom ≫ H.preimage u,?_,?_⟩
  · rw [Category.assoc]
    exact hp
  rw [Category.assoc]
  exact congrArg End.asHom (hm.trans he)

end Nilsson.Motive
