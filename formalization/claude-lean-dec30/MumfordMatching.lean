import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic

/-!
# MumfordMatching

The combinatorial pairing step behind the CM weight argument: a sign
pattern balances in a column exactly when there is a fixed-point-free
involutive permutation of the slots that pairs opposite signs in that
column. Everything is proved; no external hypothesis is needed.
-/

namespace MumfordMatching

variable {I : Type*} [Fintype I]

/-- The pairing function built from a bijection between the `true` slots
and the `false` slots. -/
noncomputable def pairFun (p : I → Bool)
    (e : {i // p i = true} ≃ {i // p i = false}) (i : I) : I :=
  if h : p i = true then (e ⟨i, h⟩).1 else (e.symm ⟨i, by simpa using h⟩).1

lemma pairFun_true (p : I → Bool) (e : {i // p i = true} ≃ {i // p i = false})
    (i : I) (h : p i = true) : pairFun p e i = (e ⟨i, h⟩).1 := by
  unfold pairFun
  rw [dif_pos h]

lemma pairFun_false (p : I → Bool) (e : {i // p i = true} ≃ {i // p i = false})
    (i : I) (h : p i = false) : pairFun p e i = (e.symm ⟨i, h⟩).1 := by
  have h' : ¬ p i = true := by simp [h]
  unfold pairFun
  rw [dif_neg h']

lemma pairFun_sign (p : I → Bool) (e : {i // p i = true} ≃ {i // p i = false})
    (i : I) : p (pairFun p e i) ≠ p i := by
  cases hi : p i with
  | false =>
    rw [pairFun_false p e i hi, (e.symm ⟨i, hi⟩).2]
    decide
  | true =>
    rw [pairFun_true p e i hi, (e ⟨i, hi⟩).2]
    decide

lemma pairFun_invol (p : I → Bool) (e : {i // p i = true} ≃ {i // p i = false})
    (i : I) : pairFun p e (pairFun p e i) = i := by
  cases hi : p i with
  | false =>
    rw [pairFun_false p e i hi, pairFun_true p e _ (e.symm ⟨i, hi⟩).2]
    show (e (e.symm ⟨i, hi⟩)).1 = i
    rw [Equiv.apply_symm_apply]
  | true =>
    rw [pairFun_true p e i hi, pairFun_false p e _ (e ⟨i, hi⟩).2]
    show (e.symm (e ⟨i, hi⟩)).1 = i
    rw [Equiv.symm_apply_apply]

/-- Scope: one column. The number of `true` slots equals the number of
`false` slots iff there is a genuine permutation `σ` of `I` that is an
involution, has no fixed points, and pairs each slot with a slot of the
opposite sign. -/
theorem column_iff (p : I → Bool) :
    (Finset.univ.filter (fun i => p i = true)).card
        = (Finset.univ.filter (fun i => p i = false)).card ↔
      ∃ σ : Equiv.Perm I, (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧
        (∀ i, p (σ i) ≠ p i) := by
  constructor
  · intro h
    have hcard : Fintype.card {i // p i = true} = Fintype.card {i // p i = false} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact h
    let e : {i // p i = true} ≃ {i // p i = false} := Fintype.equivOfCardEq hcard
    let σ : Equiv.Perm I :=
      ⟨pairFun p e, pairFun p e, pairFun_invol p e, pairFun_invol p e⟩
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro i
      exact pairFun_invol p e i
    · intro i hfix
      have hs := pairFun_sign p e i
      exact hs (congrArg p hfix)
    · intro i
      exact pairFun_sign p e i
  · rintro ⟨σ, hinv, -, hs⟩
    apply le_antisymm
    · apply Finset.card_le_card_of_injOn σ
      · intro a ha
        have h1 : p a = true := by simpa using ha
        have h2 := hs a
        rw [h1] at h2
        simpa using h2
      · intro a _ b _ hab
        have := congrArg σ hab
        rwa [hinv, hinv] at this
    · apply Finset.card_le_card_of_injOn σ
      · intro a ha
        have h1 : p a = false := by simpa using ha
        have h2 := hs a
        rw [h1] at h2
        simpa using h2
      · intro a _ b _ hab
        have := congrArg σ hab
        rwa [hinv, hinv] at this

/-- Scope: all columns, one involution per column (pointwise form). -/
theorem columns_iff {J : Type*} (s : I → J → Bool) :
    (∀ j, (Finset.univ.filter (fun i => s i j = true)).card
        = (Finset.univ.filter (fun i => s i j = false)).card) ↔
      ∀ j, ∃ σ : Equiv.Perm I, (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧
        (∀ i, s (σ i) j ≠ s i j) := by
  constructor
  · intro h j
    exact (column_iff (fun i => s i j)).1 (h j)
  · intro h j
    exact (column_iff (fun i => s i j)).2 (h j)

/-- Scope: all columns, with the family of involutions `σ : J → Perm I`
chosen simultaneously for every column. -/
theorem family_iff {J : Type*} (s : I → J → Bool) :
    (∀ j, (Finset.univ.filter (fun i => s i j = true)).card
        = (Finset.univ.filter (fun i => s i j = false)).card) ↔
      ∃ σ : J → Equiv.Perm I, ∀ j, (∀ i, σ j (σ j i) = i) ∧
        (∀ i, σ j i ≠ i) ∧ (∀ i, s (σ j i) j ≠ s i j) := by
  constructor
  · intro h
    choose σ hσ using fun j => (column_iff (fun i => s i j)).1 (h j)
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩ j
    exact (column_iff (fun i => s i j)).2 ⟨σ j, hσ j⟩

end MumfordMatching

#print axioms MumfordMatching.column_iff
#print axioms MumfordMatching.columns_iff
#print axioms MumfordMatching.family_iff
