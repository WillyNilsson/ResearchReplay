module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.NormNum

/-!
# Invariant tensor coordinates in the finite cycle rank test

The coefficient module Q carries the invariants of the complementary
graded object. In a sector the diagonal isometry group acts only on
the indexing wedges. A transitive surviving set of coordinates gives
an actual linear equivalence with Q.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module Finset
open scoped Classical

variable {K V Q T I : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

theorem transport [Fintype I] (A B : Finset I) (h : A.card = B.card) :
    ∃ e : Equiv.Perm I, A.map e.toEmbedding = B := by
  let f : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  let e := f.extendSubtype
  refine ⟨e,?_⟩
  apply eq_of_subset_of_card_le _ (by rw [card_map,h])
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact f.extendSubtype_mem i hi

theorem sign_zero {x : Q} (h : x = (-1:K) • x) : x = 0 := by
  have he : (2:K) • x = 0 := by
    rw [show (2:K) = 1+1 by norm_num, add_smul, one_smul]
    rw [neg_smul,one_smul] at h
    exact (congrArg (x+·) h).trans (add_neg_cancel x)
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

structure Coordinates (K V T Q : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Q] [Module K Q] where
  read : V →ₗ[K] (T → Q)
  faithful : Function.Injective read

namespace Coordinates

variable (C : Coordinates K V T Q)

omit [CharZero K] in
theorem dim (P : T → Prop) (survives : ∃ t, P t)
    (support : ∀ v t, ¬ P t → C.read v t = 0)
    (same : ∀ v s t, P s → P t → C.read v s = C.read v t)
    (pairing : ∀ q : Q, ∃ v, ∀ t, P t → C.read v t = q) :
    finrank K V = finrank K Q := by
  obtain ⟨t,ht⟩ := survives
  let f := (LinearMap.proj t).comp C.read
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      apply C.faithful
      funext s
      by_cases hs : P s
      · exact (same v s t hs ht).trans (h.trans (same w t s ht hs))
      rw [support v s hs,support w s hs]
    intro q
    obtain ⟨v,hv⟩ := pairing q
    exact ⟨v,hv t ht⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq

omit [CharZero K] in
theorem zero (h : ∀ v t, C.read v t = 0) : finrank K V = 0 := by
  have ht : Subsingleton V := ⟨by
    intro x y
    apply C.faithful
    funext t
    rw [h,h]⟩
  exact Module.finrank_zero_of_subsingleton

end Coordinates
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.transport
#print axioms Nilsson.FiniteCycle.Coordinates.dim
