module

public import Nilsson.FourMainReduction

/-! # Assembling independent adjoint lifts -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Finset
open scoped Classical

universe u

variable {G K I R : Type*} [Group G] [Field K] {T : Column.{_,_,u} G K}
  {C : CM G K I} {N : Subgroup G} {A : R → Ideal T} {B : R → Set (Column.{_,_,u} G K)}

/-- Per ideal, realize the required inner action without changing
the CM factors or any other ideal. The omitted orthogonal case may
also use a reflection in N. -/
def localAd (C : CM G K I) (N : Subgroup G) (A : R → Ideal T) (i : R) :
    Set ((A i).J ≃ₗ[K] (A i).J) :=
  {a | ∃ h ∈ N, C.trivial h ∧ (A i).adjoint h = a ∧ ∀ j, j ≠ i → (A j).adjoint h = 1}

theorem independent (a : ∀ i, (A i).J ≃ₗ[K] (A i).J)
    (h : ∀ i, a i ∈ localAd C N A i) (s : Finset R) :
    ∃ g ∈ N, C.trivial g ∧
      (∀ i ∈ s, (A i).adjoint g = a i) ∧ (∀ i ∉ s, (A i).adjoint g = 1) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,N.one_mem,map_one C.line,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,hg',he,hf⟩ := ih
    obtain ⟨u,hu,hu',hs,ht⟩ := h i
    refine ⟨g*u,N.mul_mem hg hu,?_,?_,?_⟩
    · unfold CM.trivial at *
      rw [map_mul,hg',hu',one_mul]
    · intro j hj
      rw [map_mul]
      rcases mem_insert.mp hj with rfl|h'
      · rw [hf _ hi,one_mul,hs]
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [ht _ hji,mul_one,he _ h']
    · intro j hj
      simp only [mem_insert,not_or] at hj
      rw [map_mul,hf j hj.2,ht j hj.1,one_mul]

theorem Reduction.of_local [Fintype R]
    (includeH : C.H ≤ N)
    (diagram : ∀ i, Ideal.Diagram C (A i) (localAd C N A i))
    (center : ∀ i, Ideal.Center C (A i) (localLift C N B i) (B i)) :
    Reduction C N A B := by
  refine ⟨includeH,⟨localAd C N A,diagram,?_⟩,center⟩
  intro a ha
  obtain ⟨g,hg,ht,he,_⟩ := independent a ha univ
  exact ⟨g,hg,ht,fun i => he i (mem_univ i)⟩

end Nilsson.FourMain

#print axioms Nilsson.FourMain.independent
#print axioms Nilsson.FourMain.Reduction.of_local
