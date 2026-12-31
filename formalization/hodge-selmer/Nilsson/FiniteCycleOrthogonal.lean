module

public import Nilsson.FiniteCycleCoordinates

/-! # Orthogonal exterior invariants, including the orientation exception -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module Finset
open scoped Classical

variable {K V Q I : Type*} [Field K] [CharZero K] [Fintype I]
    [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

/-- The factor on a pair of basis wedges for reflection of axis i. -/
def axis (K : Type*) [Field K] (A B : Finset I) (i : I) : K :=
  if (i ∈ A ↔ i ∈ B) then 1 else -1

/-- Coordinates on the sector of exterior degrees m,n. A pair of
reflections preserves orientation. Signed permutation matrices act
on diagonal entries by permutation, since the two signs cancel.
The last field supplies the invariant induced by the form. -/
structure Orthogonal (K I V Q : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Q] [Module K Q] (m n : ℕ) extends Coordinates K V (Finset I × Finset I) Q where
  degree : ∀ v A B, read v (A,B) ≠ 0 → A.card = m ∧ B.card = n
  double : ∀ v A B i j, read v (A,B) = (axis K A B i * axis K A B j) • read v (A,B)
  perm : ∀ v A (e : Equiv.Perm I), read v (A,A) =
    read v (A.map e.toEmbedding,A.map e.toEmbedding)
  form : m = n → ∀ q : Q, ∃ v, ∀ A : Finset I, A.card = m → read v (A,A) = q

namespace Orthogonal

variable {m n : ℕ} (C : Orthogonal K I V Q m n)

def Full : Prop := ∀ v A B i, C.read v (A,B) = axis K A B i • C.read v (A,B)

theorem orientation (v : V) (A B : Finset I) (h : C.read v (A,B) ≠ 0) :
    A = B ∨ (¬ C.Full ∧ Aᶜ = B) := by
  by_cases e : A = B
  · exact Or.inl e
  have he : ¬ ∀ i, i ∈ A ↔ i ∈ B := fun p => e (Finset.ext p)
  obtain ⟨i,hi⟩ := not_forall.mp he
  right
  constructor
  · intro full
    have hh := full v A B i
    rw [axis,ite_eq_right hi] at hh
    exact h (sign_zero hh)
  ext j
  rw [mem_compl]
  have hj : ¬ (j ∈ A ↔ j ∈ B) := by
    intro ht
    have hh := C.double v A B i j
    rw [axis,axis,ite_eq_right hi,ite_eq_left ht,mul_one] at hh
    exact h (sign_zero hh)
  tauto

theorem support (ok : C.Full ∨ m+n ≠ Fintype.card I) (v : V) (A B : Finset I)
    (h : C.read v (A,B) ≠ 0) : A = B ∧ A.card = m ∧ m = n ∧ m ≤ Fintype.card I := by
  obtain ⟨ha,hb⟩ := C.degree _ _ _ h
  rcases C.orientation v A B h with rfl|⟨hf,rfl⟩
  · exact ⟨rfl,ha,ha.symm.trans hb,ha ▸ A.card_le_univ⟩
  have hc := A.card_le_univ
  rw [card_compl] at hb
  exact False.elim ((ok.resolve_left hf) (by omega))

theorem dim (ok : C.Full ∨ m+n ≠ Fintype.card I) :
    finrank K V = if m = n ∧ m ≤ Fintype.card I then finrank K Q else 0 := by
  split
  next h =>
    obtain ⟨A,_,ha⟩ := exists_subset_card_eq
      (show m ≤ (univ : Finset I).card by rw [card_univ]; exact h.2)
    apply C.toCoordinates.dim (fun p => p.1 = p.2 ∧ p.1.card = m) ⟨(A,A),rfl,ha⟩
    · rintro v ⟨B,D⟩ hn
      by_contra hb
      obtain ⟨he,hb',_⟩ := C.support ok v B D hb
      exact hn ⟨he,hb'⟩
    · rintro v ⟨B,D⟩ ⟨E,F⟩ ⟨hb',hb⟩ ⟨he',he⟩
      change B = D at hb'
      change E = F at he'
      subst D F
      obtain ⟨e,he'⟩ := transport B E (hb.trans he.symm)
      simpa only [he'] using C.perm v B e
    · intro q
      obtain ⟨v,hv⟩ := C.form h.1 q
      exact ⟨v,by rintro ⟨B,D⟩ ⟨hh,hb⟩; change B = D at hh; subst D; exact hv _ hb⟩
  next h =>
    apply C.toCoordinates.zero
    rintro v ⟨A,B⟩
    by_contra hn
    exact h (C.support ok v A B hn).2.2

end Orthogonal
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Orthogonal.orientation
#print axioms Nilsson.FiniteCycle.Orthogonal.dim
