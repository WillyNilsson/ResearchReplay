module

public import Nilsson.FiniteCyclePairForm
public import Nilsson.FiniteCyclePairSign

/-!
# Nonvanishing of the invariant powers in a symplectic basis

At a complete frame every surviving summand of the alternatization
is +1. Characteristic zero makes the normalization invertible.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Finset Module Function Equiv
open scoped Classical

variable {K E I J Q : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Q] [Module K Q] [Fintype J] [DecidableEq J]

structure Darboux (B : Form K E) (u : Basis (I × Bool) K E) : Prop where
  entry : ∀ i j, B (u i) (u j) = if i.1 = j.1 then block K i.2 j.2 else 0

def frame (x : J → I) : J × Bool → I × Bool := fun p => (x p.1,p.2)

namespace Darboux
variable {B : Form K E} {u : Basis (I × Bool) K E} (A : Darboux B u)

include A in
theorem term (x : J → I) (hx : Injective x) (σ : Perm (J × Bool)) :
    σ.sign • raw B (u ∘ frame x ∘ σ) = if Paired σ then 1 else 0 := by
  simp only [raw,Function.comp_apply,A.entry,frame,hx.eq_iff]
  split
  next h =>
    simp_rw [h _,ite_true]
    rw [h.sign K,Units.smul_def,← Int.cast_smul_eq_zsmul K,smul_eq_mul,← Int.cast_mul,
      ← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one]
  next h =>
    unfold Paired at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),smul_zero]

include A in
theorem nonzero [CharZero K] (x : J → I) (hx : Injective x) :
    alt B J (u ∘ frame x) ≠ 0 := by
  rw [alt_eval]
  simp_rw [Function.comp_assoc,A.term x hx]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_ne_zero.mpr (card_pos.mpr
    ⟨1,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩).ne'

include A in
theorem realizes [CharZero K] (x : J → I) (hx : Injective x) (q : Q) :
    ∃ f : one B Q (J × Bool), f.val (u ∘ frame x) = q := by
  let c := alt B J (u ∘ frame x)
  let f := (alt B J).smulRight (c⁻¹ • q)
  have hf : f ∈ one B Q (J × Bool) := by
    intro g hg y
    change alt B J (g ∘ y) • (c⁻¹ • q) = alt B J y • (c⁻¹ • q)
    rw [alt_invariant B J g hg y]
  refine ⟨⟨f,hf⟩,?_⟩
  change c • c⁻¹ • q = q
  exact smul_inv_smul₀ (A.nonzero x hx) _

end Darboux
end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.Darboux.term
#print axioms Nilsson.FiniteCycle.Exterior.Darboux.nonzero
#print axioms Nilsson.FiniteCycle.Exterior.Darboux.realizes
