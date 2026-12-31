module

public import Nilsson.FourSharpCentralizer

/-!
# Polarization on the multiplicity blocks

On each paired pair of irreducibles, one nonzero entry of the
multiplicity pairing recovers the condition on their common factors.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Centralizer

open Module Finset
open scoped Classical

variable {K I : Type*} [Field K]
    {J : I → Type*} {U : I → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

structure Pairing (K : Type*) [Field K] (J : I → Type*) (U : I → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] where
  B : Space J U →ₗ[K] Space J U →ₗ[K] K
  β : ∀ i j, U i →ₗ[K] U j →ₗ[K] K
  m : Sigma J → Sigma J → K
  entry : ∀ (p q : Sigma J) (x : U p.1) (y : U q.1),
    B (put p x) (put q y) = m p q * β p.1 q.1 x y

namespace Pairing

variable (A : Pairing K J U)

def isometry (f : Space J U ≃ₗ[K] Space J U) :=
  ∀ x y, A.B (f x) (f y) = A.B x y

def preserves (g : ∀ i, U i ≃ₗ[K] U i) :=
  ∀ (i j : I), (∃ (a : J i) (b : J j), A.m ⟨i,a⟩ ⟨j,b⟩ ≠ 0) →
    ∀ x y, A.β i j (g i x) (g j y) = A.β i j x y

variable {f : Space J U ≃ₗ[K] Space J U} {g : ∀ i, U i ≃ₗ[K] U i}

theorem necessary (h : Acts f g) (hf : A.isometry f) : A.preserves g := by
  rintro i j ⟨a,b,hn⟩ x y
  have hh := hf (put ⟨i,a⟩ x) (put ⟨j,b⟩ y)
  rw [h.single,h.single,A.entry,A.entry] at hh
  exact mul_left_cancel₀ hn hh

variable [Fintype I] [∀ i, Fintype (J i)]

theorem spread (x : Space J U) : ∑ p, put p (x p) = x :=
  Finset.univ_sum_single x

theorem sufficient (h : Acts f g) (hg : A.preserves g) : A.isometry f := by
  intro x y
  rw [← spread x,← spread y]
  simp only [map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p _
  rw [h.single,h.single,A.entry,A.entry]
  by_cases hn : A.m p q = 0
  · rw [hn,zero_mul,zero_mul]
  rw [hg _ _ ⟨p.2,q.2,hn⟩]

theorem centralizer [∀ i, Nonempty (J i)] :
    Comm f ∧ A.isometry f ↔ ∃ g, Acts f g ∧ A.preserves g := by
  constructor
  · rintro ⟨h,hf⟩
    obtain ⟨g,hg,_⟩ := h.uniform
    exact ⟨g,hg,A.necessary hg hf⟩
  rintro ⟨g,h,hg⟩
  exact ⟨h.comm,A.sufficient h hg⟩

end Pairing
end Nilsson.FourSharp.Centralizer

#print axioms Nilsson.FourSharp.Centralizer.Pairing.necessary
#print axioms Nilsson.FourSharp.Centralizer.Pairing.centralizer
