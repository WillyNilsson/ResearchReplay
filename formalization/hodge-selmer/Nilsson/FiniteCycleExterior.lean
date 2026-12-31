module

public import Nilsson.FiniteCycleRanks
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Invariant alternating forms with coefficients in a trivial representation

The quantified isometries act on arbitrary vectors. We will derive
the dimensions directly on these spaces without assuming the
existence of any invariant tensors.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Finset Module
open scoped Classical

variable {K E I J L : Type*} [Field K] [AddCommGroup E] [Module K E]

abbrev Form (K E : Type*) [Field K] [AddCommGroup E] [Module K E] :=
  E →ₗ[K] E →ₗ[K] K

def Preserves (B : Form K E) (g : End K E) := ∀ x y, B (g x) (g y) = B x y

theorem preserves_basis (B : Form K E) (u : Basis I K E) (v : I → E)
    (h : ∀ i j, B (v i) (v j) = B (u i) (u j)) :
    Preserves B (u.constr K v) := by
  let g := u.constr K v
  have he : B.compl₁₂ g g = B := by
    apply u.ext
    intro i
    apply u.ext
    intro j
    simpa [g] using h i j
  intro x y
  exact congrArg (fun f : Form K E => f x y) he

variable (B : Form K E) (Q : Type*) [AddCommGroup Q] [Module K Q]

def one (J : Type*) : Submodule K (E [⋀^J]→ₗ[K] Q) where
  carrier := {f | ∀ g, Preserves B g → ∀ x : J → E, f (g ∘ x) = f x}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro f h hf hh g hg x
    simp only [add_apply,hf g hg,hh g hg]
  smul_mem' := by
    intro c f hf g hg x
    simp only [smul_apply,hf g hg]

def two (J L : Type*) : Submodule K (E [⋀^J]→ₗ[K] (E [⋀^L]→ₗ[K] Q)) where
  carrier := {f | ∀ g, Preserves B g → ∀ (x : J → E) (y : L → E),
    f (g ∘ x) (g ∘ y) = f x y}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by
    intro f h hf hh g hg x y
    simp only [add_apply,hf g hg,hh g hg]
  smul_mem' := by
    intro c f hf g hg x y
    simp only [smul_apply,hf g hg]

variable {B Q}

theorem order {x : J → I} {y : L → I} (hx : Function.Injective x)
    (hy : Function.Injective y) (e : Set.range x = Set.range y) :
    ∃ σ : J ≃ L, x = y ∘ σ := by
  let f := Equiv.ofInjective x hx
  let g := Equiv.ofInjective y hy
  let h : Set.range x ≃ Set.range y := Equiv.subtypeEquivRight fun _ => by rw [e]
  refine ⟨(f.trans h).trans g.symm,?_⟩
  funext j
  have he : g (g.symm (h (f j))) = h (f j) := g.apply_symm_apply _
  exact (congrArg Subtype.val he).symm

def flip (K : Type*) [Field K] (a b : I) := if a = b then (-1:K) else 1

theorem flip_sq (K : Type*) [Field K] (a b : I) : flip K a b * flip K a b = 1 := by
  unfold flip
  split <;> simp

theorem flip_prod (K : Type*) [Field K] [Fintype J] (x : J → I) (hx : Function.Injective x)
    (i : I) : (∏ j, flip K i (x j)) = if i ∈ Set.range x then (-1:K) else 1 := by
  split
  next h =>
    obtain ⟨j,rfl⟩ := h
    rw [prod_eq_single_of_mem j (mem_univ j) (fun k _ h => by
      exact ite_eq_right (fun e => h (hx e.symm)))]
    simp [flip]
  next h => exact prod_eq_one (fun j _ => ite_eq_right (fun e => h ⟨j,e.symm⟩))

end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.preserves_basis
#print axioms Nilsson.FiniteCycle.Exterior.flip_prod
