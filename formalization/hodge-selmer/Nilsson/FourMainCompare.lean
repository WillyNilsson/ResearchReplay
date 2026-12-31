module

public import Nilsson.FourMainCM
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin

/-!
# Padding comparison tensors by CM slots

The weight of a dual slot already includes the minus sign. Only
one coordinate for each conjugate pair is stored. The conjugate
exponent is its negative.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Finset
open scoped Classical

variable {G K I : Type*} [Group G] [Field K]

/-- Exactly the integers expressible as a sum of n signs. -/
def Allowed (n : ℕ) (b : ℤ) := - (n:ℤ) ≤ b ∧ b ≤ n ∧ (b+n)%2 = 0

theorem signs_iff {n : ℕ} {b : ℤ} :
    Allowed n b ↔ ∃ r : Fin n → Bool, ∑ j, sign (r j) = b := by
  have eq (s : Finset (Fin n)) :
      ∑ j : Fin n, sign (decide (j ∈ s)) = 2 * (s.card:ℤ) - n := by
    have e (j : Fin n) : sign (decide (j ∈ s)) = (if j ∈ s then (2:ℤ) else 0) - 1 := by
      by_cases hj : j ∈ s <;> simp [hj,sign]
    simp_rw [e, sum_sub_distrib,← sum_filter]
    simp [mul_comm]
  unfold Allowed
  constructor
  · intro h
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin n))) (n := ((b+n)/2).toNat) (by simp; omega)
    exact ⟨fun j => decide (j ∈ s),by rw [eq,hs]; omega⟩
  · rintro ⟨r,rfl⟩
    let s := univ.filter fun j => r j = true
    have es (j) : decide (j ∈ s) = r j := by simp [s]
    have h := eq s
    simp_rw [es] at h
    have hc := s.card_le_univ
    rw [Fintype.card_fin] at hc
    omega

theorem completion (m : ℕ) (b : I → ℤ) (h : ∀ i, Allowed m (-b i)) :
    ∃ r : Fin m → Rows I, ∀ i, b i + ∑ j, sign (r j i) = 0 := by
  choose v hv using (fun i => signs_iff.mp (h i))
  exact ⟨fun j i => v i j,fun i => by rw [hv]; omega⟩

namespace CM
variable (C : CM G K I)

/-- Stabilization input on length n+m. For an intertwiner from A to B
the relation R g z means z times the transform of the map by g equals
the map itself. This hypothesis concerns only those tensors which
are balanced at *every* conjugate pair. -/
def Test (m : ℕ) (b : I → ℤ) (R : G → Kˣ → Prop) : Prop :=
  ∀ r : Fin m → Rows I, (∀ i, b i + ∑ j, sign (r j i) = 0) →
    ∀ g, R g (∏ j, C.line g (r j))

/-- Lemma compare in arbitrary length and with any number of CM slots.
The parity condition is automatic when the total length is even. -/
theorem Test.compare {C : CM G K I} {m : ℕ} {b : I → ℤ} {R : G → Kˣ → Prop}
    (test : C.Test m b R) (h : ∀ i, Allowed m (-b i)) {g : G} (hg : C.trivial g) :
    R g 1 := by
  obtain ⟨r,hr⟩ := completion m b h
  have hh := test r hr g
  simpa [(C.trivial_iff _).mp hg] using hh

theorem Test.four {C : CM G K I} {n : ℕ} {b : I → ℤ} {R : G → Kˣ → Prop}
    (test : C.Test (4-n) b R) (hn : n ≤ 4) (parity : ∀ i, Allowed n (b i))
    (bound : ∀ i, |b i| ≤ (4:ℤ) - n) {g : G} (hg : C.trivial g) :
    R g 1 := by
  apply test.compare _ hg
  intro i
  have hh := parity i
  have hb := abs_le.mp (bound i)
  unfold Allowed at *
  omega

theorem Test.two {C : CM G K I} {n : ℕ} {b : I → ℤ} {R : G → Kˣ → Prop}
    (test : C.Test (4-n) b R) (hn : n ≤ 2) (parity : ∀ i, Allowed n (b i))
    {g : G} (hg : C.trivial g) : R g 1 := by
  apply test.four (by omega) parity _ hg
  intro i
  have hh := parity i
  unfold Allowed at hh
  rw [abs_le]
  omega

theorem Test.three {C : CM G K I} {b : I → ℤ} {R : G → Kˣ → Prop}
    (test : C.Test 1 b R) (h : ∀ i, b i = 1 ∨ b i = -1)
    {g : G} (hg : C.trivial g) : R g 1 := by
  apply test.compare _ hg
  intro i
  have := h i
  unfold Allowed
  omega

theorem Test.fourth {C : CM G K I} {b : I → ℤ} {R : G → Kˣ → Prop}
    (test : C.Test 0 b R) (h : ∀ i, b i = 0)
    {g : G} (hg : C.trivial g) : R g 1 := by
  apply test.compare _ hg
  intro i
  rw [h]
  exact ⟨by decide,by decide,by decide⟩

end CM
end Nilsson.FourMain

#print axioms Nilsson.FourMain.signs_iff
#print axioms Nilsson.FourMain.CM.Test.compare
#print axioms Nilsson.FourMain.CM.Test.four
#print axioms Nilsson.FourMain.CM.Test.two
#print axioms Nilsson.FourMain.CM.Test.three
