module

public import Nilsson.FiniteCycleCoordinates

/-! # Symplectic exterior invariants by complete pairs -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module Finset
open scoped Classical

variable {K V Q I : Type*} [Field K] [CharZero K] [Fintype I]
    [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

def pairs (A : Finset I) : Finset (I × Bool) := A ×ˢ univ

omit [Fintype I] in
theorem pairs_card (A : Finset I) : (pairs A).card = 2*A.card := by
  simp [pairs,mul_comm]

/-- Simultaneous sign reversal on a symplectic pair is an isometry.
Pair permutations act on complete pairs without a sign. The last
field uses the divided powers of the invariant bivector. -/
structure Symplectic (K I V Q : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Q] [Module K Q] (m : ℕ) extends Coordinates K V (Finset (I × Bool)) Q where
  degree : ∀ v A, read v A ≠ 0 → A.card = m
  sign : ∀ v A i, read v A =
    (if ((i,true) ∈ A ↔ (i,false) ∈ A) then 1 else (-1:K)) • read v A
  perm : ∀ v A (e : Equiv.Perm I), read v (pairs A) = read v (pairs (A.map e.toEmbedding))
  form : ∀ q : Q, ∃ v, ∀ A : Finset I, 2*A.card = m → read v (pairs A) = q

namespace Symplectic

variable {m : ℕ} (C : Symplectic K I V Q m)

theorem complete (v : V) (A : Finset (I × Bool)) (h : C.read v A ≠ 0) :
    ∃ B, A = pairs B ∧ 2*B.card = m := by
  have he (i : I) : (i,true) ∈ A ↔ (i,false) ∈ A := by
    by_contra hn
    have hh := C.sign v A i
    rw [ite_eq_right hn] at hh
    exact h (sign_zero hh)
  let B := univ.filter (fun i => (i,true) ∈ A)
  have ha : A = pairs B := by
    ext ⟨i,b⟩
    cases b <;> simp [pairs,B,he]
  refine ⟨B,ha,?_⟩
  rw [← pairs_card,← ha]
  exact C.degree _ _ h

include C in
theorem dim : finrank K V = if ∃ k ≤ Fintype.card I, 2*k = m then finrank K Q else 0 := by
  split
  next h =>
    obtain ⟨k,hk,hm⟩ := h
    obtain ⟨A,_,ha⟩ := exists_subset_card_eq
      (show k ≤ (univ : Finset I).card by rw [card_univ]; exact hk)
    apply C.toCoordinates.dim (fun t => ∃ B, t = pairs B ∧ 2*B.card = m)
      ⟨pairs A,A,rfl,by rw [ha,hm]⟩
    · intro v t hn
      by_contra hb
      exact hn (C.complete v t hb)
    · rintro v _ _ ⟨B,rfl,hb⟩ ⟨E,rfl,he⟩
      obtain ⟨e,he'⟩ := transport B E (by omega)
      simpa only [he'] using C.perm v B e
    · intro q
      obtain ⟨v,hv⟩ := C.form q
      exact ⟨v,by rintro _ ⟨B,rfl,hb⟩; exact hv _ hb⟩
  next h =>
    apply C.toCoordinates.zero
    intro v t
    by_contra hn
    obtain ⟨B,_,hb⟩ := C.complete v t hn
    exact h ⟨_,B.card_le_univ,hb⟩

end Symplectic
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Symplectic.complete
#print axioms Nilsson.FiniteCycle.Symplectic.dim
