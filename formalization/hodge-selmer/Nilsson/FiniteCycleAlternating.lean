module

public import Nilsson.FiniteCycleFrames

/-! # Exact symplectic invariants on a single exterior factor -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Finset Module Function Equiv
open scoped Classical

variable {K E I J Q : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [AddCommGroup Q] [Module K Q] [Fintype I] [Fintype J]

def reindex (B : Form K E) (Q : Type*) [AddCommGroup Q] [Module K Q] {L : Type*}
    (σ : J ≃ L) : one B Q J ≃ₗ[K] one B Q L where
  toFun f := ⟨f.val.domDomCongr σ,fun g hg x => f.property g hg (x ∘ σ)⟩
  invFun f := ⟨f.val.domDomCongr σ.symm,fun g hg x => f.property g hg (x ∘ σ.symm)⟩
  left_inv f := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    change f.val ((x ∘ σ.symm) ∘ σ) = f.val x
    simp [Function.comp_def]
  right_inv f := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    change f.val ((x ∘ σ) ∘ σ.symm) = f.val x
    simp [Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Darboux
variable {B : Form K E} {u : Basis (I × Bool) K E} (A : Darboux B u)

include A in
theorem injective (x : J → I) (hx : Injective x) :
    Injective (fun f : one B Q (J × Bool) => f.val (u ∘ frame x)) := by
  intro f g h
  apply Subtype.ext
  apply u.ext_alternating
  intro y hy
  by_cases hn : ∃ t : one B Q (J × Bool), t.val (u ∘ y) ≠ 0
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨S,he,hc⟩ := A.support t y hy ht
    rw [Fintype.card_prod,Fintype.card_bool] at hc
    let e := Fintype.equivOfCardEq (show Fintype.card J = Fintype.card S by omega)
    let z := (Subtype.val : S → I) ∘ e
    have hz : Injective z := Subtype.val_injective.comp e.injective
    have hr : Set.range y = Set.range (frame z) := by
      rw [he]
      ext p
      constructor
      · rintro ⟨⟨i,b⟩,rfl⟩
        obtain ⟨j,rfl⟩ := e.surjective i
        exact ⟨(j,b),rfl⟩
      rintro ⟨⟨j,b⟩,rfl⟩
      exact ⟨(e j,b),rfl⟩
    obtain ⟨σ,hσ⟩ := order hy (frame_injective z hz) hr
    rw [hσ]
    change f.val ((u ∘ frame z) ∘ σ) = g.val ((u ∘ frame z) ∘ σ)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm,A.diagonal f z x hz hx,
      A.diagonal g z x hz hx]
    exact congrArg (Equiv.Perm.sign σ • ·) h
  push Not at hn
  exact (hn f).trans (hn g).symm

include A in
theorem symplectic (Q : Type*) [AddCommGroup Q] [Module K Q] (m : ℕ) :
    finrank K (one B Q (Fin m)) =
      if ∃ k ≤ Fintype.card I, 2*k = m then finrank K Q else 0 := by
  split
  next h =>
    obtain ⟨k,hk,rfl⟩ := h
    obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card I by simpa)
    let σ := Fintype.equivOfCardEq
      (show Fintype.card (Fin (2*k)) = Fintype.card (Fin k × Bool) by simp [mul_comm])
    rw [(reindex B Q σ).finrank_eq]
    let e : (one B Q (Fin k × Bool)) →ₗ[K] Q := {
      toFun f := f.val (u ∘ frame x)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    have he : Bijective e := ⟨A.injective x x.injective,A.realizes x x.injective⟩
    exact (LinearEquiv.ofBijective e he).finrank_eq
  next h =>
    have hz (f : one B Q (Fin m)) : f = 0 := by
      apply Subtype.ext
      apply u.ext_alternating
      intro a ha
      change f.val (u ∘ a) = 0
      by_contra hn
      obtain ⟨S,_,hc⟩ := A.support f a ha hn
      exact h ⟨_,Fintype.card_le_of_injective (Subtype.val : S → I) Subtype.val_injective,
        by simpa using hc⟩
    have hs : Subsingleton (one B Q (Fin m)) := ⟨fun f g => (hz f).trans (hz g).symm⟩
    exact finrank_zero_of_subsingleton

end Darboux
end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.Darboux.injective
#print axioms Nilsson.FiniteCycle.Exterior.Darboux.symplectic
