module

public import Nilsson.ShaAffineSymbol
import Mathlib.Tactic.Abel

/-! Interpretation of the dependence obstruction on actual first
cohomology, with the quotient by constant functions on the roots. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Action
open Module LinearMap

variable {E Γ : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]
  {M : Plane E} (A : Action Γ M)

def cocycles : Submodule F (Γ → E) where
  carrier := {x | A.Cocycle x}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro x y hx hy g h
    change A.Cocycle x at hx
    change A.Cocycle y at hy
    simp only [Pi.add_apply,hx g h,hy g h,map_add]
    abel
  smul_mem' := by
    intro c x hx g h
    change A.Cocycle x at hx
    simp only [Pi.smul_apply,hx g h,smul_add,map_smul]

def coboundary : E →ₗ[F] A.cocycles where
  toFun z := ⟨fun g => z + A.ρ g z,by
    intro g h
    change z + A.ρ (g*h) z = z + A.ρ g z + A.ρ g (z + A.ρ h z)
    rw [A.comp,map_add,add_assoc,← add_assoc (A.ρ g z),ZModModule.add_self,zero_add]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    ext g
    change x+y + A.ρ g (x+y) = (x + A.ρ g x) + (y + A.ρ g y)
    rw [map_add,add_add_add_comm]
  map_smul' := by
    intro c x
    apply Subtype.ext
    ext g
    change c • x + A.ρ g (c • x) = c • (x + A.ρ g x)
    rw [map_smul,smul_add]

abbrev H1 := A.cocycles ⧸ range A.coboundary

def cls (x : Γ → E) (hx : A.Cocycle x) : A.H1 :=
  (range A.coboundary).mkQ ⟨x,hx⟩

theorem dependent_iff (x y : Γ → E) (hx : A.Cocycle x) (hy : A.Cocycle y) :
    A.Dependent x y ↔ A.cls y hy ∈ F ∙ A.cls x hx := by
  rw [Submodule.mem_span_singleton]
  let X : A.cocycles := ⟨x,hx⟩
  let Y : A.cocycles := ⟨y,hy⟩
  have he (b : F) : b • A.cls x hx = A.cls y hy ↔
      ∃ z, ∀ g, y g = z + A.ρ g z + b • x g := by
    change b • (range A.coboundary).mkQ X = (range A.coboundary).mkQ Y ↔ _
    rw [eq_comm,← sub_eq_zero,← map_smul,← map_sub,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero,mem_range]
    refine exists_congr fun z => ?_
    constructor
    · intro hz g
      apply sub_eq_iff_eq_add.mp
      exact (congrArg (fun t : A.cocycles => t.val g) hz).symm
    intro hz
    apply Subtype.ext
    ext g
    exact (sub_eq_iff_eq_add.mpr (hz g)).symm
  simp_rw [he]
  exact exists_comm

theorem nonscalar (x y : Γ → E) (γ : Γ → F) (hx : A.Cocycle x) (hy : A.Cocycle y)
    (hi : LinearIndependent F ![A.cls x hx,A.cls y hy]) : ¬ A.ScalarClass x y γ := by
  rw [A.scalar_iff,A.dependent_iff _ _ hx hy,Submodule.mem_span_singleton]
  have hx0 : A.cls x hx ≠ 0 := hi.ne_zero 0
  rw [LinearIndependent.pair_iff' hx0] at hi
  exact fun ⟨b,hb⟩ => hi b hb

def trivialRootCochains (x : Γ → E) : Submodule F (Γ → E → F) where
  carrier := {u | ∃ (f : E → F) (c : Γ → F), ∀ g t,
    u g t = f t + A.act x g f t + c g}
  zero_mem' := ⟨0,0,fun _ _ => by simp [act]⟩
  add_mem' := by
    rintro u v ⟨f,c,hc⟩ ⟨k,b,hb⟩
    refine ⟨f+k,c+b,fun g t => ?_⟩
    simp only [Pi.add_apply,hc,hb,act,Function.comp_apply]
    abel
  smul_mem' := by
    rintro a u ⟨f,c,hc⟩
    refine ⟨a • f,a • c,fun g t => ?_⟩
    simp only [Pi.smul_apply,hc,act,Function.comp_apply,smul_add]

theorem root_quotient_nonzero (x y : Γ → E) (γ : Γ → F) (hx : A.Cocycle x)
    (hy : A.Cocycle y) (hi : LinearIndependent F ![A.cls x hx,A.cls y hy]) :
    (A.trivialRootCochains x).mkQ (fun g => M.affine (γ g) (y g)) ≠ 0 := by
  rw [Submodule.mkQ_apply,ne_eq,Submodule.Quotient.mk_eq_zero]
  rintro ⟨f,c,h⟩
  exact A.nonscalar x y γ hx hy hi ⟨f,c,fun g => funext (h g)⟩

end Nilsson.ShaBase.Action
end
