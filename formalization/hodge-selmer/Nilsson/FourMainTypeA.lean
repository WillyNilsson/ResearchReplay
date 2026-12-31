module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
public import Nilsson.FourMainCompare

/-! # The entire type A list, from exterior eigenvalue choices -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.TypeA

open Finset
open scoped Classical

variable (P Q : Type*) [Fintype P] [Fintype Q]

/-- The basis of the jth exterior power selects distinct eigenvectors
in each of the two eigenspaces. -/
def exponents (j : ℕ) : Set ℤ :=
  {z | ∃ (s : Finset P) (t : Finset Q), s.card + t.card = j ∧
    (s.card:ℤ) - t.card = z}

def width (d j p : ℕ) := min (min j (d-j)) (min p (d-p))

theorem spectrum (j : ℕ) (z : ℤ) :
    z ∈ exponents P Q j ↔
      ∃ r : ℕ, j - Fintype.card Q ≤ r ∧ r ≤ min j (Fintype.card P) ∧
        z = 2 * (r:ℤ) - j := by
  constructor
  · rintro ⟨s,t,hs,rfl⟩
    have := s.card_le_univ
    have := t.card_le_univ
    exact ⟨s.card,by omega⟩
  · rintro ⟨r,h,h',rfl⟩
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset P)) (n := r)
      (by rw [card_univ]; omega)
    obtain ⟨t,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset Q)) (n := j-r)
      (by rw [card_univ]; omega)
    exact ⟨s,t,by omega⟩

/-- The extremal weights occur, with half-spread exactly the
displayed minimum. -/
theorem spread (j : ℕ) (h : j ≤ Fintype.card P + Fintype.card Q) :
    ∃ a b, IsLeast (exponents P Q j) a ∧ IsGreatest (exponents P Q j) b ∧
      b - a = 2 * (width (Fintype.card P + Fintype.card Q) j (Fintype.card P):ℤ) := by
  let l := j - Fintype.card Q
  let r := min j (Fintype.card P)
  refine ⟨2*(l:ℤ)-j,2*(r:ℤ)-j,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact (spectrum _ _ _ _).mpr ⟨l,by unfold l; omega⟩
  · intro z hz
    obtain ⟨k,hk,hk',rfl⟩ := (spectrum _ _ _ _).mp hz
    unfold l
    omega
  · exact (spectrum _ _ _ _).mpr ⟨r,by unfold r; omega⟩
  · intro z hz
    obtain ⟨k,hk,hk',rfl⟩ := (spectrum _ _ _ _).mp hz
    unfold r
    omega
  unfold l r width
  omega

theorem width_one {d j p : ℕ} (hj : 0 < j) (hjd : j < d) (hp : 0 < p) (hpd : p < d) :
    width d j p = 1 ↔ j = 1 ∨ j+1 = d ∨ p = 1 ∨ p+1 = d := by
  unfold width
  omega

/-- Lemma list (i). The active embeddings can be indexed by any
type. If even one interior exterior power passes at every active
place, the entire list passes. -/
theorem interior {I : Type*} {d j : ℕ} (p : I → ℕ)
    (hj : 2 ≤ j) (hjd : j+2 ≤ d) (pass : ∀ i, width d j (p i) = 1) :
    (∀ i, p i = 1 ∨ p i+1 = d) ∧
      (∀ k, 0 < k → k < d → ∀ i, width d k (p i) = 1) := by
  unfold width at *
  exact ⟨fun i => by have := pass i; omega,
    fun k hk hd i => by have := pass i; omega⟩

/-- In a balanced or almost-balanced signature the fundamental
width is also exactly the number of standards or dual standards. -/
theorem balanced {d j p : ℕ} (h : |2*(p:ℤ)-d| ≤ 1) :
    width d j p = min j (d-j) := by
  rw [abs_le] at h
  unfold width
  omega

end Nilsson.FourMain.TypeA

#print axioms Nilsson.FourMain.TypeA.spectrum
#print axioms Nilsson.FourMain.TypeA.spread
#print axioms Nilsson.FourMain.TypeA.interior
#print axioms Nilsson.FourMain.TypeA.balanced
