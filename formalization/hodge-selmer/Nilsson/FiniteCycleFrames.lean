module

public import Nilsson.FiniteCycleDarboux

/-! # The complete-frame constraint on symplectic invariants -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Finset Module Function Equiv
open scoped Classical

variable {K E I J Q : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [AddCommGroup Q] [Module K Q] [Fintype J]

omit [Fintype J] in
theorem frame_injective (x : J → I) (hx : Injective x) : Injective (frame x) := by
  intro i j h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (hx h₁) h₂

theorem flip_pair (K : Type*) [Field K] (i : I) (j : I × Bool) :
    flip K (i,false) j * flip K (i,true) j = flip K i j.1 := by
  obtain ⟨j,b⟩ := j
  cases b <;> simp [flip]

namespace Darboux
variable {B : Form K E} {u : Basis (I × Bool) K E} (A : Darboux B u)

include A in
theorem together (f : one B Q J) (x : J → I × Bool) (hx : Injective x)
    (h : f.val (u ∘ x) ≠ 0) (i : I) :
    (i,false) ∈ Set.range x ↔ (i,true) ∈ Set.range x := by
  let v := fun j : I × Bool => flip K i j.1 • u j
  have hg := preserves_basis B u v (by
    intro a b
    simp only [v,map_smul,LinearMap.smul_apply,smul_eq_mul,A.entry]
    split
    next he => rw [he,← mul_assoc,flip_sq,one_mul]
    simp)
  have he := f.property _ hg (u ∘ x)
  simp only [Function.comp_def,Basis.constr_basis,v] at he
  rw [AlternatingMap.map_smul_univ] at he
  simp_rw [← flip_pair K i,prod_mul_distrib,flip_prod K x hx] at he
  by_contra hn
  apply h
  apply sign_zero (K:=K)
  by_cases ha : (i,false) ∈ Set.range x
  · have hb : (i,true) ∉ Set.range x := fun hb => hn ⟨fun _ => hb, fun _ => ha⟩
    simpa only [Function.comp_def,ha,hb,↓reduceIte,mul_one] using he.symm
  have hb : (i,true) ∈ Set.range x := by tauto
  simpa only [Function.comp_def,ha,hb,↓reduceIte,one_mul] using he.symm

include A in
theorem support [Fintype I] (f : one B Q J) (x : J → I × Bool) (hx : Injective x)
    (h : f.val (u ∘ x) ≠ 0) :
    ∃ S : Set I, Set.range x = Set.range (frame (Subtype.val : S → I)) ∧
      2 * Fintype.card S = Fintype.card J := by
  let S : Set I := {i | (i,false) ∈ Set.range x}
  have he : Set.range x = Set.range (frame (Subtype.val : S → I)) := by
    ext ⟨i,b⟩
    have hh : (i,b) ∈ Set.range x ↔ i ∈ S := by
      cases b
      · rfl
      · exact (A.together f x hx h i).symm
    rw [hh]
    constructor
    · exact fun hi => ⟨(⟨i,hi⟩,b),rfl⟩
    rintro ⟨⟨j,d⟩,hjd⟩
    exact (show (j:I) = i from congrArg Prod.fst hjd) ▸ j.property
  refine ⟨S,he,?_⟩
  clear_value S
  obtain ⟨σ,_⟩ := order hx (frame_injective Subtype.val Subtype.val_injective) he
  simpa only [Fintype.card_prod,Fintype.card_bool,mul_comm] using (Fintype.card_congr σ).symm

omit [CharZero K] [Fintype J] in
include A in
theorem diagonal [Finite J] (f : one B Q (J × Bool)) (x y : J → I)
    (hx : Injective x) (hy : Injective y) :
    f.val (u ∘ frame x) = f.val (u ∘ frame y) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair x y hx hy
  have hg := preserves_basis B u (u ∘ frame σ) (by
    intro i j
    simp only [Function.comp_apply,A.entry,frame,σ.injective.eq_iff])
  have he := f.property _ hg (u ∘ frame x)
  simpa only [Function.comp_def,Basis.constr_basis,frame,hσ] using he.symm

end Darboux
end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.Darboux.together
#print axioms Nilsson.FiniteCycle.Exterior.Darboux.support
