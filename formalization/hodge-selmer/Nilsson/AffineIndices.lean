module

public import Nilsson.AffineWitness
public import Mathlib.Data.Finset.Prod

/-!
Count the independent positions in the symmetric horizontal matrix.
The diagonal contributes one position precisely when the page number
does not exceed m. The shifted off-diagonal positions form an ordinary
strict triangle, including the empty cases.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

variable {m r : ℕ}

def eligible (r : ℕ) (p : Fin m × Fin m) : Prop :=
  p.1 ≤ p.2 ∧ kept (g p.1,g p.2) ∧ r ≤ depth p.1 p.2 ∧ r ≤ depth p.2 p.1

instance (r : ℕ) (p : Fin m × Fin m) : Decidable (eligible r p) := by
  unfold eligible
  infer_instance

abbrev Upper (m r : ℕ) := {p : Fin m × Fin m // eligible r p}

theorem eligible_iff (hr : 2 ≤ r) (j t : Fin m) :
    eligible r (j,t) ↔ (r ≤ j.val+1 ∧ j.val+r ≤ t.val) ∨ (j = t ∧ j.val+1 = m ∧ r ≤ m) := by
  simp only [eligible,kept_gg,depth,bottom]
  split_ifs <;> omega

abbrev Separated (m r : ℕ) :=
  {p : Fin m × Fin m // r ≤ p.1.val+1 ∧ p.1.val+r ≤ p.2.val}
abbrev Last (m r : ℕ) := {j : Fin m // j.val+1 = m ∧ r ≤ m}

def joinIndices (m : ℕ) (hr : 2 ≤ r) : Separated m r ⊕ Last m r → Upper m r
  | .inl p => ⟨p.val,(eligible_iff hr _ _).mpr (.inl p.property)⟩
  | .inr i => ⟨(i.val,i.val),(eligible_iff hr _ _).mpr (.inr ⟨rfl,i.property⟩)⟩

theorem joinIndices_bij (m : ℕ) (hr : 2 ≤ r) : Function.Bijective (joinIndices m hr) := by
  constructor
  · rintro (⟨⟨i,j⟩,hi⟩|⟨i,hi⟩) (⟨⟨a,b⟩,ha⟩|⟨a,ha⟩) he <;>
      simp only [joinIndices,Subtype.mk.injEq,Prod.mk.injEq] at he
    · simp [he]
    · simp only at hi; omega
    · simp only at ha; omega
    · simp [he]
  rintro ⟨⟨j,t⟩,hp⟩
  rcases (eligible_iff hr _ _).mp hp with h|⟨rfl,h⟩
  · exact ⟨.inl ⟨(j,t),h⟩,rfl⟩
  exact ⟨.inr ⟨j,h⟩,rfl⟩

abbrev Triangle (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def shiftedTriangle (m : ℕ) (hr : 2 ≤ r) :
    Separated m r ≃ Triangle (m+2-2*r) where
  toFun := by
    rintro ⟨⟨j,t⟩,hj,ht⟩
    simp only at hj ht
    exact ⟨(⟨j.val+1-r,by omega⟩,⟨t.val+2-2*r,by omega⟩),by simp; omega⟩
  invFun := by
    rintro ⟨⟨j,t⟩,h⟩
    simp only at h
    exact ⟨(⟨j.val+r-1,by omega⟩,⟨t.val+2*r-2,by omega⟩),by simp; omega⟩
  left_inv := by
    rintro ⟨⟨j,t⟩,hj,ht⟩
    simp only at hj ht
    simp [Fin.ext_iff]; omega
  right_inv := by
    rintro ⟨⟨j,t⟩,h⟩
    simp [Fin.ext_iff]; omega

theorem triangle_card (n : ℕ) : Fintype.card (Triangle n) = n.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))

theorem last_card (m : ℕ) (hr : 2 ≤ r) :
    Fintype.card (Last m r) = if r ≤ m then 1 else 0 := by
  split
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨⟨m-1,by omega⟩,by simp; omega⟩,by
      rintro ⟨j,h⟩
      apply Subtype.ext
      apply Fin.ext; simp only
      omega⟩
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun i => by have h := i.property; omega⟩

theorem upper_card (m : ℕ) (hr : 2 ≤ r) :
    Fintype.card (Upper m r) = (if r ≤ m then 1 else 0) + (m+2-2*r).choose 2 := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (joinIndices_bij m hr)),
    Fintype.card_sum,Fintype.card_congr (shiftedTriangle m hr),triangle_card,last_card m hr,
    add_comm]

end Nilsson.Affine
