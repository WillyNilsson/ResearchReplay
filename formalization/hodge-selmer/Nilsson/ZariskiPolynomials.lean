module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! Polynomial functions of ordinary matrix entries on GL. We use the
common-zero formulation of Zariski closure, with no topology on K. -/
@[expose] public section
noncomputable section
namespace Nilsson.MatrixClosure
open Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

abbrev GL (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := V ≃ₗ[K] V

def entry (x : V) (l : Dual K V) : GL K V → K := fun u => l (u x)

def entries (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Set (GL K V → K) := {f | ∃ x l, f = entry x l}

def poly (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Subalgebra K (GL K V → K) := Algebra.adjoin K (entries K V)

theorem entry_mem (x : V) (l : Dual K V) : entry x l ∈ poly K V :=
  Algebra.subset_adjoin ⟨x,l,rfl⟩

def Locus (S : Set (GL K V)) (u : GL K V) : Prop :=
  ∀ f ∈ poly K V, (∀ v ∈ S, f v = 0) → f u = 0

def Closed (S : Set (GL K V)) : Prop := ∀ u, Locus S u → u ∈ S

def DenseIn (S T : Set (GL K V)) : Prop := ∀ u ∈ T, Locus S u

variable (R : GL K V → GL K W → Prop)

/-- Matrix functions which can be expressed in polynomial coordinates
on the second group, on every related pair. -/
def factors : Subalgebra K (GL K V → K) where
  carrier := {f | ∃ g ∈ poly K W, ∀ u v, R u v → f u = g v}
  algebraMap_mem' c := ⟨_,(poly K W).algebraMap_mem c,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f h ⟨g,hg,e⟩ ⟨k,hk,d⟩
    exact ⟨_,add_mem hg hk,fun u v r => congrArg₂ (· + ·) (e u v r) (d u v r)⟩
  mul_mem' := by
    rintro f h ⟨g,hg,e⟩ ⟨k,hk,d⟩
    exact ⟨_,mul_mem hg hk,fun u v r => congrArg₂ (· * ·) (e u v r) (d u v r)⟩

theorem factors_iff (f : GL K V → K) :
    f ∈ factors R ↔ ∃ g ∈ poly K W, ∀ u v, R u v → f u = g v := Iff.rfl

theorem scalar (c : K) : (fun _ => c) ∈ factors R :=
  (factors R).algebraMap_mem c

end Nilsson.MatrixClosure
