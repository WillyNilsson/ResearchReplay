module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Centralizer of the multiplicity endomorphisms in Theorem splitonly

Write the total representation as a family of copies of U i,
one for each basis index of its multiplicity space. The elementary
matrix operations on copies recover a unique common action on U i.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Centralizer

open Module
open scoped Classical

variable {K I : Type*} [Field K]
    {J : I → Type*} {U : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

abbrev Space {I : Type*} (J : I → Type*) (U : I → Type*) :=
  ∀ p : Sigma J, U p.1

def put (p : Sigma J) (x : U p.1) : Space J U := Pi.single p x

theorem get (p : Sigma J) (x : U p.1) : put p x p = x := by simp [put]

def putLinear (K : Type*) [Field K] [∀ i, Module K (U i)] (p : Sigma J) :
    U p.1 →ₗ[K] Space J U :=
  LinearMap.single K (fun q : Sigma J => U q.1) p

def transfer (i : I) (a b : J i) (x : Space J U) : Space J U :=
  put ⟨i,a⟩ (x ⟨i,b⟩)

def Comm (f : Space J U ≃ₗ[K] Space J U) :=
  ∀ i (a b : J i) x, f (transfer i a b x) = transfer i a b (f x)

def block (f : Space J U ≃ₗ[K] Space J U) (i : I) (a : J i) : U i →ₗ[K] U i :=
  (LinearMap.proj (ι:=Sigma J) (φ:=fun p => U p.1) ⟨i,a⟩).comp
    (f.toLinearMap.comp (putLinear K ⟨i,a⟩))

variable {f : Space J U ≃ₗ[K] Space J U}

theorem Comm.inverse (h : Comm f) : Comm f.symm := by
  intro i a b x
  apply f.injective
  rw [f.apply_symm_apply,h,f.apply_symm_apply]

theorem Comm.apply (h : Comm f) (i : I) (a b : J i) (x : Space J U) :
    f x ⟨i,b⟩ = block f i a (x ⟨i,b⟩) := by
  have he := congrFun (h i a b x) ⟨i,a⟩
  simp only [transfer,get] at he
  exact he.symm

def Comm.unit (h : Comm f) (i : I) (a : J i) : U i ≃ₗ[K] U i where
  toLinearMap := block f i a
  invFun := block f.symm i a
  left_inv x := by
    change block f.symm i a (f (put ⟨i,a⟩ x) ⟨i,a⟩) = x
    rw [← h.inverse.apply i a a (f (put ⟨i,a⟩ x)),f.symm_apply_apply,get]
  right_inv x := by
    change block f i a (f.symm (put ⟨i,a⟩ x) ⟨i,a⟩) = x
    rw [← h.apply i a a (f.symm (put ⟨i,a⟩ x)),f.apply_symm_apply,get]

def Acts (f : Space J U ≃ₗ[K] Space J U) (g : ∀ i, U i ≃ₗ[K] U i) :=
  ∀ (x : Space J U) (p : Sigma J), f x p = g p.1 (x p)

theorem Comm.uniform (h : Comm f) [∀ i, Nonempty (J i)] :
    ∃! g : ∀ i, U i ≃ₗ[K] U i, Acts f g := by
  let a := fun i => Classical.choice (inferInstance : Nonempty (J i))
  refine ⟨fun i => h.unit i (a i),fun x p => h.apply _ (a _) _ _,?_⟩
  intro g hg
  funext i
  apply LinearEquiv.ext
  intro x
  have he := hg (put ⟨i,a i⟩ x) ⟨i,a i⟩
  rw [get] at he
  exact he.symm

theorem Acts.single {g : ∀ i, U i ≃ₗ[K] U i} (h : Acts f g) (p : Sigma J) (x : U p.1) :
    f (put p x) = put p (g p.1 x) := by
  funext q
  rw [h]
  by_cases e : q = p
  · subst q
    rw [get,get]
  simp [put,Pi.single_eq_of_ne e]

theorem Acts.comm {g : ∀ i, U i ≃ₗ[K] U i} (h : Acts f g) : Comm f := by
  intro i a b x
  rw [transfer,h.single,transfer,h]

end Nilsson.FourSharp.Centralizer

#print axioms Nilsson.FourSharp.Centralizer.Comm.uniform
#print axioms Nilsson.FourSharp.Centralizer.Acts.comm
