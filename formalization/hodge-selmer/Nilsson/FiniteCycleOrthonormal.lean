module

public import Nilsson.FiniteCycleGram

/-! # Exact orthogonal invariants on two exterior factors -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Module Finset
open scoped Classical

variable {K E I Q : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [AddCommGroup Q] [Module K Q] {m n : ℕ}

structure Orthonormal (B : Form K E) (u : Basis I K E) : Prop where
  entry : ∀ i j, B (u i) (u j) = if i = j then 1 else 0

namespace Orthonormal
variable {B : Form K E} {u : Basis I K E} (A : Orthonormal B u)

include A in
theorem support (f : two B Q (Fin m) (Fin n)) (x : Fin m → I) (y : Fin n → I)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (h : f.val (u ∘ x) (u ∘ y) ≠ 0) : Set.range x = Set.range y := by
  ext i
  let v := fun j => flip K i j • u j
  have hg := preserves_basis B u v (by
    intro a b
    simp only [v,map_smul,LinearMap.smul_apply,smul_eq_mul,A.entry]
    split
    next he => subst b; rw [mul_one,flip_sq]
    simp)
  have he := f.property _ hg (u ∘ x) (u ∘ y)
  simp only [Function.comp_def,Basis.constr_basis,v] at he
  rw [AlternatingMap.map_smul_univ f.val,smul_apply,AlternatingMap.map_smul_univ,
    flip_prod K x hx,flip_prod K y hy,smul_smul] at he
  by_contra hn
  apply h
  apply sign_zero (K:=K)
  by_cases ha : i ∈ Set.range x
  · have hb : i ∉ Set.range y := fun hb => hn ⟨fun _ => hb, fun _ => ha⟩
    simpa only [Function.comp_def,ha,hb,↓reduceIte,mul_one] using he.symm
  have hb : i ∈ Set.range y := by tauto
  simpa only [Function.comp_def,ha,hb,↓reduceIte,one_mul] using he.symm

omit [CharZero K] in
include A in
theorem diagonal (f : two B Q (Fin m) (Fin m)) (x y : Fin m → I)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    f.val (u ∘ x) (u ∘ x) = f.val (u ∘ y) (u ∘ y) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair x y hx hy
  have hg := preserves_basis B u (u ∘ σ) (by
    intro i j
    simp only [Function.comp_apply,A.entry,σ.injective.eq_iff])
  have he := f.property _ hg (u ∘ x) (u ∘ x)
  simpa only [Function.comp_def,Basis.constr_basis,hσ] using he.symm

include A in
theorem injective (x : Fin m → I) (hx : Function.Injective x) :
    Function.Injective (fun f : two B Q (Fin m) (Fin m) => f.val (u ∘ x) (u ∘ x)) := by
  intro f g h
  apply Subtype.ext
  apply u.ext_alternating
  intro a ha
  apply u.ext_alternating
  intro b hb
  by_cases e : Set.range b = Set.range a
  · obtain ⟨σ,he⟩ := order hb ha e
    subst b
    change f.val (u ∘ a) ((u ∘ a) ∘ σ) = g.val (u ∘ a) ((u ∘ a) ∘ σ)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm,A.diagonal f a x ha hx,
      A.diagonal g a x ha hx]
    exact congrArg (Equiv.Perm.sign σ • ·) h
  have hz (t : two B Q (Fin m) (Fin m)) : t.val (u ∘ a) (u ∘ b) = 0 := by
    by_contra hn
    exact e (A.support t a b ha hb hn).symm
  exact (hz f).trans (hz g).symm

include A in
theorem orthogonal [Fintype I] (Q : Type*) [AddCommGroup Q] [Module K Q] (m n : ℕ) :
    finrank K (two B Q (Fin m) (Fin n)) =
      if m = n ∧ m ≤ Fintype.card I then finrank K Q else 0 := by
  split
  next h =>
    obtain ⟨rfl,hle⟩ := h
    obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m) ≤ Fintype.card I by simpa)
    let e : (two B Q (Fin m) (Fin m)) →ₗ[K] Q := {
      toFun f := f.val (u ∘ x) (u ∘ x)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    have he : Function.Bijective e :=
      ⟨A.injective x x.injective, fun q => ⟨⟨gram B _ q,gram_invariant B _ q⟩,
        gram_basis B u A.entry x x.injective q⟩⟩
    exact (LinearEquiv.ofBijective e he).finrank_eq
  next h =>
    have hz (f : two B Q (Fin m) (Fin n)) : f = 0 := by
      apply Subtype.ext
      apply u.ext_alternating
      intro a ha
      apply u.ext_alternating
      intro b hb
      change f.val (u ∘ a) (u ∘ b) = 0
      by_contra hn
      obtain ⟨σ,_⟩ := order ha hb (A.support f a b ha hb hn)
      exact h ⟨by simpa using Fintype.card_congr σ,by simpa using Fintype.card_le_of_injective a ha⟩
    have hs : Subsingleton (two B Q (Fin m) (Fin n)) :=
      ⟨fun f g => (hz f).trans (hz g).symm⟩
    exact finrank_zero_of_subsingleton

end Orthonormal
end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.Orthonormal.support
#print axioms Nilsson.FiniteCycle.Exterior.Orthonormal.orthogonal
