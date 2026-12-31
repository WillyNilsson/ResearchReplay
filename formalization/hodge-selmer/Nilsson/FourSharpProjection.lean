module

public import Nilsson.FourSharpLines

/-! # Projecting a full determinant onto a prescribed block decomposition -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lines

open Function Finset Equiv
open scoped Classical

variable {K V : Type*} [Field K] {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]

def keep (u : J → V) (v : L → V) (A : Tensor K V (J ⊕ L)) : Tensor K V (J ⊕ L) :=
  fun x => if (∀ i, x (Sum.inl i) ∈ Set.range u) ∧ (∀ j, x (Sum.inr j) ∈ Set.range v)
    then A x else 0

/-- The projections onto the two blocks give precisely the product,
with our unnormalized convention. Iteration gives any finite splitting. -/
theorem projection (K : Type*) [Field K] {u : J → V} {v : L → V}
    (h : Injective (Sum.elim u v)) :
    keep u v (volume K (Sum.elim u v)) = tensor (volume K u) (volume K v) := by
  have hu : Injective u := h.comp Sum.inl_injective
  have hv : Injective v := h.comp Sum.inr_injective
  funext x
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have he : x = Sum.elim a b := by funext i; cases i <;> rfl
  change keep _ _ _ x = volume K u a * volume K v b
  by_cases hn : volume K u a * volume K v b = 0
  · rw [hn]
    unfold keep
    split
    next ht =>
      by_contra ht'
      have hi := ((describes h).mp ht').1
      exact mul_ne_zero
        ((describes hu).mpr ⟨hi.comp Sum.inl_injective,ht.1⟩)
        ((describes hv).mpr ⟨hi.comp Sum.inr_injective,ht.2⟩) hn
    rfl
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨σ,hσ⟩ := support ha
  obtain ⟨τ,hτ⟩ := support hb
  have hs : x = Sum.elim u v ∘ Equiv.Perm.sumCongr σ τ := by
    rw [he,hσ,hτ]
    funext i
    cases i <;> rfl
  rw [keep,ite_eq_left ⟨((describes hu).mp ha).2,((describes hv).mp hb).2⟩,
    hs,hσ,hτ,eval K h,eval K hu,eval K hv,Perm.sign_sumCongr,Units.val_mul,Int.cast_mul]

theorem doubled (K : Type*) [Field K] [CharZero K] [Fintype V] {u v : J → V}
    (hv : Injective v) (f : V → V) (hf : ∀ i, f (u i) = v i) :
    (∑ x : J → V, volume K u x * volume K v (f ∘ x)) ≠ 0 := by
  rw [contraction K hv f hf]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'

end Nilsson.FourSharp.Lines

#print axioms Nilsson.FourSharp.Lines.projection
#print axioms Nilsson.FourSharp.Lines.doubled
