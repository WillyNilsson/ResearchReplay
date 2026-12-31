module

public import Nilsson.FiniteCycleCutoff
public import Nilsson.FiniteCycleOrthogonal
public import Nilsson.FiniteCycleSymplectic

/-!
# Rank formulas after the graded Künneth decomposition

The rational numerical space in Sectors already carries the specified
geometric projector. In even degree the two groups of alternating slots
give two exterior indices. In odd degree geometric symmetrization gives
a single exterior index on the 2t slots.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module Finset

attribute [local instance] Sectors.groups Sectors.mods Sectors.dims

abbrev EvenIndex (t : ℕ) := Fin (t+1) × Fin (t+1)

structure EvenData (K I : Type*) [Field K] [CharZero K] (p : ℕ → ℕ) (t : ℕ) where
  S : Sectors K (EvenIndex t)
  Q : EvenIndex t → Type
  [groups : ∀ i, AddCommGroup (Q i)]
  [mods : ∀ i, Module K (Q i)]
  [dims : ∀ i, FiniteDimensional K (Q i)]
  C : ∀ i, Orthogonal K I (S.V i) (Q i) i.1.val i.2.val
  diagonal : ∀ i, finrank K (Q (i,i)) = p (t-i.val)

structure OddData (K I : Type*) [Field K] [CharZero K] (p : ℕ → ℕ) (t : ℕ) where
  S : Sectors K (Fin (2*t+1))
  Q : Fin (2*t+1) → Type
  [groups : ∀ i, AddCommGroup (Q i)]
  [mods : ∀ i, Module K (Q i)]
  [dims : ∀ i, FiniteDimensional K (Q i)]
  C : ∀ i, Symplectic K I (S.V i) (Q i) i.val
  even : ∀ i : Fin (2*t+1), Even i.val → finrank K (Q i) = p (t-i.val/2)

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] {p : ℕ → ℕ} {t : ℕ}

namespace EvenData

attribute [local instance] EvenData.groups EvenData.mods EvenData.dims

variable (B : EvenData K I p t)

/-- Allow either a reflection or a geometric restriction excluding
the orientation character whenever the coefficient space is nonzero. -/
def Regular : Prop := ∀ i, (B.C i).Full ∨ i.1.val+i.2.val ≠ Fintype.card I ∨ Subsingleton (B.Q i)

theorem sector (ok : B.Regular) (i : EvenIndex t) :
    finrank K (B.S.V i) =
      if i.1.val = i.2.val ∧ i.1.val ≤ Fintype.card I then finrank K (B.Q i) else 0 := by
  rcases ok i with h|h|h
  · exact (B.C i).dim (Or.inl h)
  · exact (B.C i).dim (Or.inr h)
  have he := (B.C i).toCoordinates.zero (fun v j => Subsingleton.elim _ _)
  rw [he,Module.finrank_zero_of_subsingleton,ite_self]

theorem rank (ok : B.Regular) : B.S.rank = cut p (Fintype.card I) t := by
  rw [Sectors.rank_eq,Fintype.sum_prod_type,cut_eq]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ i), B.sector ok]
  · simp [B.diagonal]
  intro j _ hj
  rw [B.sector ok]
  exact ite_eq_right (fun h => hj (Fin.ext h.1.symm))

theorem full (h : ∀ i, (B.C i).Full) : B.S.rank = cut p (Fintype.card I) t :=
  B.rank (fun i => Or.inl (h i))

/-- The complement in degree r has dimension u-s, hence the weaker
bound u suffices. The two alternatives cover d and e in Corollary geom. -/
theorem geometric (u : ℕ) (support : ∀ i, Nontrivial (B.Q i) →
      t ≤ i.1.val + u ∧ t ≤ i.2.val + u)
    (outside : Fintype.card I + 2*u < 2*t ∨ 2*t < Fintype.card I) :
    B.S.rank = cut p (Fintype.card I) t := by
  apply B.rank
  intro i
  right
  rcases subsingleton_or_nontrivial (B.Q i) with h|h
  · exact Or.inr h
  left
  have he := support i h
  omega

end EvenData

namespace OddData

attribute [local instance] OddData.groups OddData.mods OddData.dims

theorem rank (B : OddData K I p t) : B.S.rank = cut p (Fintype.card I) t := by
  rw [Sectors.rank_eq,cut_odd]
  apply sum_congr rfl
  intro i _
  rw [(B.C i).dim]
  split
  next h =>
    obtain ⟨k,_,hk⟩ := h
    exact B.even i ⟨k,by omega⟩
  rfl

end OddData
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.EvenData.rank
#print axioms Nilsson.FiniteCycle.EvenData.geometric
#print axioms Nilsson.FiniteCycle.OddData.rank
