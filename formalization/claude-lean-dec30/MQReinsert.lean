import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQReinsert

This file formalizes the counting step of the manuscript:
"Removing one largest letter and reinserting it bounds the count by `(u+1)2^u`".

Instead of an injective code into `Fin u → Bool`, we use a direct finite recursion,
which the task allows. We define `comps u`, a finset of lists. We show that it contains
every list of positive naturals with sum `u`, and that it has at most `2^u` elements.

The recursion is the standard one. A composition of `n+1` arises from a composition
of `n` in one of two ways: prepend a part `1`, or increase the first part by one.
-/

namespace MQReinsert

/-- All entries of the list are positive. -/
def Pos (l : List ℕ) : Prop := ∀ x ∈ l, 0 < x

/-- Increase the head of a list by one. The empty list becomes `[1]`. -/
def bump : List ℕ → List ℕ
  | [] => [1]
  | a :: t => (a + 1) :: t

/-- A finite superset of the compositions of `n`, built by recursion. -/
def comps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (comps n).image (List.cons 1) ∪ (comps n).image bump

lemma comps_card (n : ℕ) : (comps n).card ≤ 2 ^ n := by
  induction n with
  | zero => simp [comps]
  | succ n ih =>
    calc (comps (n + 1)).card
        ≤ ((comps n).image (List.cons 1)).card + ((comps n).image bump).card := by
          simp only [comps]; exact Finset.card_union_le _ _
      _ ≤ (comps n).card + (comps n).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih ih
      _ = 2 ^ (n + 1) := by ring

lemma mem_comps : ∀ (n : ℕ) (l : List ℕ), Pos l → l.sum = n → l ∈ comps n := by
  intro n
  induction n with
  | zero =>
    intro l hp hs
    cases l with
    | nil => simp [comps]
    | cons a t =>
      have ha : 0 < a := hp a (by simp)
      rw [List.sum_cons] at hs
      omega
  | succ n ih =>
    intro l hp hs
    cases l with
    | nil => simp at hs
    | cons a t =>
      rw [List.sum_cons] at hs
      have ha : 0 < a := hp a (by simp)
      have ht : Pos t := fun x hx => hp x (by simp [hx])
      simp only [comps, Finset.mem_union, Finset.mem_image]
      by_cases h1 : a = 1
      · subst h1
        left
        exact ⟨t, ih t ht (by omega), rfl⟩
      · right
        refine ⟨(a - 1) :: t, ih _ ?_ ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact ht x hx
        · rw [List.sum_cons]; omega
        · simp only [bump]
          rw [show a - 1 + 1 = a by omega]

-- Scope: any finite set of compositions of `u` (lists of positive naturals with sum `u`)
-- has at most `2^u` elements.
theorem card_le_two_pow (u : ℕ) (S : Finset (List ℕ))
    (hS : ∀ l ∈ S, Pos l ∧ l.sum = u) : S.card ≤ 2 ^ u := by
  have hsub : S ⊆ comps u := by
    intro l hl
    exact mem_comps u l (hS l hl).1 (hS l hl).2
  exact le_trans (Finset.card_le_card hsub) (comps_card u)

lemma length_le_sum (l : List ℕ) (hp : Pos l) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 : 0 < a := hp a (by simp)
    have h2 := ih (fun x hx => hp x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Insert `M` into `l` at position `i`. -/
def reins (M : ℕ) (l : List ℕ) (i : ℕ) : List ℕ := l.take i ++ M :: l.drop i

/-- All reinsertions of `M` into members of `comps u`, at positions `0, …, u`. -/
def insSet (M u : ℕ) : Finset (List ℕ) :=
  (comps u ×ˢ Finset.range (u + 1)).image (fun p => reins M p.1 p.2)

-- Scope: any finite set of lists, each obtained by inserting a fixed `M` at some position
-- into a composition of `u`, has at most `(u+1) * 2^u` elements.
theorem card_reinsert_le (M u : ℕ) (T : Finset (List ℕ))
    (hT : ∀ L ∈ T, ∃ l i, Pos l ∧ l.sum = u ∧ i ≤ l.length ∧ L = reins M l i) :
    T.card ≤ (u + 1) * 2 ^ u := by
  have hsub : T ⊆ insSet M u := by
    intro L hL
    obtain ⟨l, i, hp, hs, hi, rfl⟩ := hT L hL
    have hl := length_le_sum l hp
    simp only [insSet, Finset.mem_image]
    exact ⟨(l, i), Finset.mem_product.mpr
      ⟨mem_comps u l hp hs, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  calc T.card ≤ (insSet M u).card := Finset.card_le_card hsub
    _ ≤ (comps u ×ˢ Finset.range (u + 1)).card := Finset.card_image_le
    _ = (comps u).card * (u + 1) := by rw [Finset.card_product, Finset.card_range]
    _ ≤ 2 ^ u * (u + 1) := Nat.mul_le_mul (comps_card u) le_rfl
    _ = (u + 1) * 2 ^ u := Nat.mul_comm _ _

lemma split_of_mem {M : ℕ} : ∀ {L : List ℕ}, M ∈ L → ∃ s t, L = s ++ M :: t
  | [], h => absurd h (by simp)
  | a :: L, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact ⟨[], L, rfl⟩
    · obtain ⟨s, t, rfl⟩ := split_of_mem h
      exact ⟨a :: s, t, rfl⟩

lemma take_len_append (s t : List ℕ) : (s ++ t).take s.length = s := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih]

lemma drop_len_append (s t : List ℕ) : (s ++ t).drop s.length = t := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih]

-- Scope: every list of positive naturals of weight `M + u` that contains `M` arises by
-- inserting `M` at some position `i ≤ length` into a composition of `u`.
theorem exists_reinsert (M u : ℕ) (L : List ℕ) (hp : Pos L) (hs : L.sum = M + u)
    (hM : M ∈ L) : ∃ l i, Pos l ∧ l.sum = u ∧ i ≤ l.length ∧ L = reins M l i := by
  obtain ⟨s, t, rfl⟩ := split_of_mem hM
  refine ⟨s ++ t, s.length, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hp x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
  · simp only [List.sum_append, List.sum_cons] at hs ⊢
    omega
  · rw [List.length_append]; omega
  · unfold reins
    rw [take_len_append, drop_len_append]

end MQReinsert

#print axioms MQReinsert.card_le_two_pow
#print axioms MQReinsert.card_reinsert_le
#print axioms MQReinsert.exists_reinsert
