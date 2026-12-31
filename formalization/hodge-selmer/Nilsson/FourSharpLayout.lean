module

public import Nilsson.FourSharpSlots
public import Nilsson.FourSharpLower
public import Nilsson.FourSharpMonomial
public import Mathlib.Logic.Equiv.Fintype

/-! # Constructing labelled slot layouts of the specified split ranks -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice

open Finset Function
open scoped Classical

variable {I : Type} [Fintype I] {U : Type} [Fintype U]

/-- Every embedding and the trivial slot are available as labels. -/
abbrev Letter (I : Type) := Option (Emb I)

abbrev Body (d : ℕ) (a : Counts I) := Σ σ, Fin d × Fin (a σ)

abbrev Slots (d : ℕ) (a : Counts I) (k : ℕ) := Body d a ⊕ Fin (2*k)

def word (d : ℕ) (a : Counts I) (k : ℕ) : Slots d a k → Letter I :=
  Sum.elim (fun p => some p.1) (fun _ => none)

theorem layout_card (d : ℕ) (a : Counts I) (k : ℕ) :
    Fintype.card (Slots d a k) = d * size a + 2*k := by
  simp [Slots,Body,Fintype.card_sigma,size,mul_sum]

theorem layout_amount (d : ℕ) (a : Counts I) (k : ℕ) (σ : Emb I) :
    amount (word d a k) σ = d * a σ := by
  rw [amount_eq,Fintype.sum_sum_type]
  rw [Fintype.sum_sigma]
  simp [word]

omit [Fintype I] in
theorem transport (f : U → Letter I) (σ τ : Emb I) (h : amount f σ = amount f τ) :
    ∃ e : Equiv.Perm U, ∀ i, f i = some σ ↔ f (e i) = some τ := by
  let S := fun t => {i : U | f i = some t}
  let e : (S σ) ≃ (S τ) := Fintype.equivOfCardEq (by
    simp only [S,Set.coe_ofPred,Fintype.card_subtype]
    exact h)
  refine ⟨e.extendSubtype,fun i => ⟨e.extendSubtype_mem i,?_⟩⟩
  intro hi
  by_contra hn
  exact e.extendSubtype_not_mem i hn hi

namespace Data
variable {J : Type*} (A : Data I J)

theorem slots {j : J} {a : Counts I} {k : ℕ}
    (fixed : ∀ σ τ, A.same j σ τ → a σ = a τ)
    (pad : A.d * size a + 2*k = A.rank j) : A.Blocks j (word A.d a k) := by
  refine ⟨(layout_card _ _ _).trans pad,?_,?_⟩
  · intro σ
    rw [layout_amount]
    exact dvd_mul_right _ _
  intro σ τ h
  apply transport
  rw [layout_amount,layout_amount,fixed _ _ h]

end Data
end Nilsson.FourSharp.Lattice

#print axioms Nilsson.FourSharp.Lattice.layout_amount
#print axioms Nilsson.FourSharp.Lattice.Data.slots
