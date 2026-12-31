module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The cost of the CM factors in a restricted realization

The invariant tensor theorem supplies a spanning set of diagrams.
Here the partial action of each factor is an intertwiner. Even if
a diagram uses an arbitrarily large tensor power, minimality forces
each individual factor to have at least as many outputs as inputs.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

open Finset

variable {Γ : Type*} [AddCommGroup Γ] (Ω : Set Γ)

def Writes (γ : Γ) (w : List Γ) : Prop := (∀ c ∈ w, c ∈ Ω) ∧ w.sum = γ

def length (γ : Γ) : ℕ := sInf {n | ∃ w, Writes Ω γ w ∧ w.length = n}

theorem length_le {γ : Γ} {w : List Γ} (h : Writes Ω γ w) : length Ω γ ≤ w.length :=
  Nat.sInf_le ⟨w,h,rfl⟩

theorem shortest {γ : Γ} (h : ∃ w, Writes Ω γ w) :
    ∃ w, Writes Ω γ w ∧ w.length = length Ω γ := by
  obtain ⟨w,hw⟩ := h
  exact Nat.sInf_mem (s := {n | ∃ w, Writes Ω γ w ∧ w.length = n}) ⟨_,w,hw,rfl⟩

section Minimal

variable {K E Z S : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Z] [Module K Z]
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]

def Equivariant (ρ : S → E →ₗ[K] E) (σ : S → Z →ₗ[K] Z) (f : E →ₗ[K] Z) : Prop :=
  ∀ s, f.comp (ρ s) = (σ s).comp f

/-- The irreducible derived type E first occurs in tensor degree d. -/
def Minimal (ρ : S → E →ₗ[K] E) (σ : ∀ n, S → V n →ₗ[K] V n) (d : ℕ) : Prop :=
  ∀ n < d, ∀ g : E →ₗ[K] V n, Equivariant ρ (σ n) g → g = 0

/-- Every factor is a neutral pair or even determinant, or an odd
determinant or CM slot of character in Ω. The latter have odd total
valence. Partial application retains all unused input slots. -/
structure Diagram (ρ : S → E →ₗ[K] E) (σ : ∀ n, S → V n →ₗ[K] V n)
    (d a : ℕ) (f : E →ₗ[K] V a) (γ : Γ) where
  I : Type
  [finite : Fintype I]
  u : I → ℕ
  v : I → ℕ
  c : I → Γ
  inputs : ∑ i, u i = d
  outputs : ∑ i, v i = a
  total : ∑ i, c i = γ
  charge : ∀ i, c i = 0 ∨ (c i ∈ Ω ∧ Odd (u i + v i))
  partialMap : ∀ i, ∃ g : E →ₗ[K] V (d - u i + v i), Equivariant ρ (σ _) g ∧
    ∃ h : V (d - u i + v i) →ₗ[K] V a, f = h.comp g

variable {Ω} {ρ : S → E →ₗ[K] E} {σ : ∀ n, S → V n →ₗ[K] V n}
    {d a : ℕ} {f : E →ₗ[K] V a} {γ : Γ}

theorem Diagram.monotone (D : Diagram Ω ρ σ d a f γ) (hm : Minimal ρ σ d)
    (hf : f ≠ 0) (i : D.I) : D.u i ≤ D.v i := by
  let := D.finite
  have hd : D.u i ≤ d := by
    apply le_trans _ D.inputs.le
    exact single_le_sum (f := D.u) (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_contra hn
  obtain ⟨g,hg,h,he⟩ := D.partialMap i
  rw [hm _ (by omega) _ hg, LinearMap.comp_zero] at he
  exact hf he

theorem Diagram.word (D : Diagram Ω ρ σ d a f γ) (hm : Minimal ρ σ d) (hf : f ≠ 0) :
    ∃ w, Writes Ω γ w ∧ d + w.length ≤ a := by
  classical
  let := D.finite
  have bound (F : Finset D.I) : ∃ w, Writes Ω (∑ i ∈ F, D.c i) w ∧
      (∑ i ∈ F, D.u i) + w.length ≤ ∑ i ∈ F, D.v i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨[], by simp [Writes]⟩
    | @insert i F hi ih =>
      obtain ⟨w,⟨hw,hs⟩,hb⟩ := ih
      rw [sum_insert hi, sum_insert hi, sum_insert hi]
      have h := D.monotone hm hf i
      rcases D.charge i with he|⟨he,k,hk⟩
      · exact ⟨w,⟨hw,by rw [he,zero_add,hs]⟩,by omega⟩
      · refine ⟨D.c i :: w,⟨?_,by rw [List.sum_cons,hs]⟩,?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl|hc
          · exact he
          exact hw c hc
        · rw [List.length_cons]; omega
  simpa only [D.inputs,D.outputs,D.total] using bound univ

/-- A nonzero character projection of an intertwiner in the diagram
span detects a nonzero diagram with exactly that character. -/
theorem of_span (hm : Minimal ρ σ d) {M : Set (E →ₗ[K] V a)}
    (π : (E →ₗ[K] V a) →ₗ[K] Z) (hp : π f ≠ 0) (hs : f ∈ Submodule.span K M)
    (model : ∀ g ∈ M, ∃ δ, Nonempty (Diagram Ω ρ σ d a g δ) ∧ (δ ≠ γ → π g = 0)) :
    (∃ w, Writes Ω γ w) ∧ d + length Ω γ ≤ a := by
  have h : ∃ g ∈ M, π g ≠ 0 := by
    by_contra! h
    apply hp
    clear hp
    induction hs using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => exact map_zero π
    | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
    | smul k x _ hx => rw [map_smul,hx,smul_zero]
  obtain ⟨g,hg,hp⟩ := h
  obtain ⟨δ,⟨D⟩,hd⟩ := model _ hg
  have he : δ = γ := by_contra fun hn => hp (hd hn)
  subst δ
  obtain ⟨w,hw,hb⟩ := D.word hm (fun h => hp (by rw [h,map_zero]))
  exact ⟨⟨w,hw⟩, (Nat.add_le_add_left (length_le Ω hw) d).trans hb⟩

end Minimal
end Nilsson.Effective

#print axioms Nilsson.Effective.Diagram.monotone
#print axioms Nilsson.Effective.Diagram.word
#print axioms Nilsson.Effective.of_span
