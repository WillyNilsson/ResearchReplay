import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Scope: the heavy–heavy edge estimate from the proof of Lemma `pis:key`.
-- The heavy forest is modelled by an edge predicate `E` with a parent
-- orientation `down` (true: row `i` is the parent of column `j`; false:
-- column `j` is the parent of row `i`). Every edge gets exactly one
-- direction. The hypotheses `hcol` and `hrow` say each vertex has at most
-- one parent. The existence of such an orientation for a forest (rooting
-- each tree) is taken as this hypothesis. The selections `sr` and `sc`
-- are arbitrary maximisers, so ties are allowed. No matching
-- decomposition is assumed; the matchings are constructed inside the proof.

open Finset

namespace ForestHeavy

lemma sum_ite_le_of_unique {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (g : α → ℝ) (B : ℝ) (huniq : ∀ a b, P a → P b → a = b)
    (hb : ∀ a, P a → g a ≤ B) (hB : 0 ≤ B) :
    ∑ a, (if P a then g a else 0) ≤ B := by
  by_cases h : ∃ a, P a
  · obtain ⟨a0, ha0⟩ := h
    rw [Finset.sum_eq_single a0]
    · rw [if_pos ha0]; exact hb a0 ha0
    · intro b _ hb0
      rw [if_neg]
      intro hPb
      exact hb0 (huniq b a0 hPb ha0)
    · intro h; exact absurd (Finset.mem_univ a0) h
  · have h' : ∀ a, ¬ P a := fun a ha => h ⟨a, ha⟩
    rw [Finset.sum_eq_zero]
    · exact hB
    · intro a _; rw [if_neg (h' a)]

lemma sum_ite_le_dominated {α : Type*} [Fintype α] (Q P : α → Prop) [DecidablePred Q]
    [DecidablePred P] (g h : α → ℝ) (hh : ∀ a, 0 ≤ h a)
    (huniq : ∀ a b, Q a → Q b → a = b) (hdom : ∀ a, Q a → ∃ b, P b ∧ g a ≤ h b) :
    ∑ a, (if Q a then g a else 0) ≤ ∑ a, (if P a then h a else 0) := by
  have hnn : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ (if P a then h a else 0) := by
    intro a _
    split_ifs
    · exact hh a
    · exact le_refl 0
  refine sum_ite_le_of_unique Q g _ huniq ?_ (Finset.sum_nonneg hnn)
  intro a ha
  obtain ⟨b, hPb, hgb⟩ := hdom a ha
  have hb : (if P b then h b else 0) ≤ ∑ a, (if P a then h a else 0) :=
    Finset.single_le_sum (f := fun a => if P a then h a else 0) hnn (Finset.mem_univ b)
  rw [if_pos hPb] at hb
  linarith

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- Cauchy–Schwarz type bound for a partial matching `P`. -/
lemma matching_bound (f : R → ℝ) (z : C → ℝ) (hf : ∀ i, 0 ≤ f i) (hz : ∀ j, 0 ≤ z j)
    (hf2 : ∑ i, f i ^ 2 ≤ 1) (hz2 : ∑ j, z j ^ 2 ≤ 1)
    (P : R → C → Prop) [∀ i j, Decidable (P i j)]
    (h1 : ∀ i j j', P i j → P i j' → j = j')
    (h2 : ∀ i i' j, P i j → P i' j → i = i') :
    ∑ i, ∑ j, (if P i j then f i * z j else 0) ≤ 1 := by
  have hpt : ∀ i j, (if P i j then f i * z j else 0) ≤
      (if P i j then f i ^ 2 / 2 else 0) + (if P i j then z j ^ 2 / 2 else 0) := by
    intro i j
    split_ifs
    · nlinarith [sq_nonneg (f i - z j), hf i, hz j]
    · linarith
  have hA : ∑ i, ∑ j, (if P i j then f i ^ 2 / 2 else 0) ≤ ∑ i, f i ^ 2 / 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact sum_ite_le_of_unique (fun j => P i j) (fun _ => f i ^ 2 / 2) _
      (fun a b ha hb => h1 i a b ha hb) (fun _ _ => le_refl _)
      (div_nonneg (sq_nonneg _) (by norm_num))
  have hB : ∑ i, ∑ j, (if P i j then z j ^ 2 / 2 else 0) ≤ ∑ j, z j ^ 2 / 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    exact sum_ite_le_of_unique (fun i => P i j) (fun _ => z j ^ 2 / 2) _
      (fun a b ha hb => h2 a b j ha hb) (fun _ _ => le_refl _)
      (div_nonneg (sq_nonneg _) (by norm_num))
  have hsplit : ∑ i, ∑ j, (if P i j then f i * z j else 0) ≤
      ∑ i, ∑ j, (if P i j then f i ^ 2 / 2 else 0)
        + ∑ i, ∑ j, (if P i j then z j ^ 2 / 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    exact hpt i j
  have e1 : ∑ i, f i ^ 2 / 2 + ∑ i, f i ^ 2 / 2 = ∑ i, f i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ j, z j ^ 2 / 2 + ∑ j, z j ^ 2 / 2 = ∑ j, z j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  linarith

-- Principal theorem: the heavy–heavy edges selected by both endpoints or by
-- neither endpoint carry total weight `∑ f_i z_j ≤ 3`. This holds for
-- nonnegative `f`, `z` with squared sums at most one, a parent orientation
-- with at most one parent per vertex, and arbitrary maximising selections
-- (ties allowed).
theorem heavy_edge_bound (E : R → C → Prop) [∀ i j, Decidable (E i j)]
    (down : R → C → Prop) [∀ i j, Decidable (down i j)]
    (hcol : ∀ i i' j, E i j → down i j → E i' j → down i' j → i = i')
    (hrow : ∀ i j j', E i j → ¬ down i j → E i j' → ¬ down i j' → j = j')
    (f : R → ℝ) (z : C → ℝ) (hf : ∀ i, 0 ≤ f i) (hz : ∀ j, 0 ≤ z j)
    (hf2 : ∑ i, f i ^ 2 ≤ 1) (hz2 : ∑ j, z j ^ 2 ≤ 1)
    (sr : R → Option C) (sc : C → Option R)
    (hsr : ∀ i j, sr i = some j → E i j ∧ ∀ j', E i j' → z j' ≤ z j)
    (hsc : ∀ j i, sc j = some i → E i j ∧ ∀ i', E i' j → f i' ≤ f i)
    (hsr' : ∀ i j, E i j → sr i ≠ none)
    (hsc' : ∀ i j, E i j → sc j ≠ none) :
    ∑ i, ∑ j, (if E i j ∧ ((sr i = some j ∧ sc j = some i) ∨
        (sr i ≠ some j ∧ sc j ≠ some i)) then f i * z j else 0) ≤ 3 := by
  classical
  -- edges chosen by both endpoints
  have hSb : (∑ i, ∑ j, if (E i j ∧ sr i = some j ∧ sc j = some i)
      then f i * z j else 0) ≤ 1 :=
    matching_bound f z hf hz hf2 hz2 (fun i j => E i j ∧ sr i = some j ∧ sc j = some i)
      (fun i j j' h h' => Option.some_injective _ (h.2.1.symm.trans h'.2.1))
      (fun i i' j h h' => Option.some_injective _ (h.2.2.symm.trans h'.2.2))
  -- non-chosen edges oriented row → column
  have hSd : (∑ i, ∑ j, if (E i j ∧ down i j ∧ sc j ≠ some i)
      then f i * z j else 0) ≤ 1 := by
    have hmatch := matching_bound f z hf hz hf2 hz2
      (fun i' j => sc j = some i' ∧ ∃ k, E k j ∧ down k j ∧ sc j ≠ some k)
      (by
        rintro i' j j' ⟨hj, i, hE, hd, hne⟩ ⟨hj', k, hE', hd', hne'⟩
        have hE1 := (hsc j i' hj).1
        have hE2 := (hsc j' i' hj').1
        have hnd1 : ¬ down i' j := by
          intro hd1
          have := hcol i i' j hE hd hE1 hd1
          subst this
          exact hne hj
        have hnd2 : ¬ down i' j' := by
          intro hd1
          have := hcol k i' j' hE' hd' hE2 hd1
          subst this
          exact hne' hj'
        exact hrow i' j j' hE1 hnd1 hE2 hnd2)
      (by
        rintro i i' j ⟨hj, -⟩ ⟨hj', -⟩
        exact Option.some_injective _ (hj.symm.trans hj'))
    refine le_trans ?_ hmatch
    refine le_trans (le_of_eq Finset.sum_comm) (le_trans ?_ (le_of_eq Finset.sum_comm))
    apply Finset.sum_le_sum
    intro j _
    refine sum_ite_le_dominated (fun i => E i j ∧ down i j ∧ sc j ≠ some i)
      (fun i' => sc j = some i' ∧ ∃ k, E k j ∧ down k j ∧ sc j ≠ some k)
      (fun i => f i * z j) (fun i => f i * z j) (fun i => mul_nonneg (hf i) (hz j)) ?_ ?_
    · rintro a b ⟨ha, hda, -⟩ ⟨hb, hdb, -⟩
      exact hcol a b j ha hda hb hdb
    · rintro a ⟨ha, hda, hne⟩
      obtain ⟨i', hi'⟩ : ∃ i', sc j = some i' := by
        cases h : sc j with
        | none => exact absurd h (hsc' a j ha)
        | some i' => exact ⟨i', rfl⟩
      exact ⟨i', ⟨hi', a, ha, hda, hne⟩,
        mul_le_mul_of_nonneg_right ((hsc j i' hi').2 a ha) (hz j)⟩
  -- non-chosen edges oriented column → row
  have hSu : (∑ i, ∑ j, if (E i j ∧ ¬ down i j ∧ sr i ≠ some j)
      then f i * z j else 0) ≤ 1 := by
    have hmatch := matching_bound f z hf hz hf2 hz2
      (fun i j' => sr i = some j' ∧ ∃ k, E i k ∧ ¬ down i k ∧ sr i ≠ some k)
      (by
        rintro i j j' ⟨hj, -⟩ ⟨hj', -⟩
        exact Option.some_injective _ (hj.symm.trans hj'))
      (by
        rintro i i' j ⟨hj, k, hE, hd, hne⟩ ⟨hj', k', hE', hd', hne'⟩
        have hE1 := (hsr i j hj).1
        have hE2 := (hsr i' j hj').1
        have hd1 : down i j := by
          by_contra hnd
          have := hrow i k j hE hd hE1 hnd
          subst this
          exact hne hj
        have hd2 : down i' j := by
          by_contra hnd
          have := hrow i' k' j hE' hd' hE2 hnd
          subst this
          exact hne' hj'
        exact hcol i i' j hE1 hd1 hE2 hd2)
    refine le_trans ?_ hmatch
    apply Finset.sum_le_sum
    intro i _
    refine sum_ite_le_dominated (fun j => E i j ∧ ¬ down i j ∧ sr i ≠ some j)
      (fun j' => sr i = some j' ∧ ∃ k, E i k ∧ ¬ down i k ∧ sr i ≠ some k)
      (fun j => f i * z j) (fun j => f i * z j) (fun j => mul_nonneg (hf i) (hz j)) ?_ ?_
    · rintro a b ⟨ha, hda, -⟩ ⟨hb, hdb, -⟩
      exact hrow i a b ha hda hb hdb
    · rintro a ⟨ha, hda, hne⟩
      obtain ⟨j', hj'⟩ : ∃ j', sr i = some j' := by
        cases h : sr i with
        | none => exact absurd h (hsr' i a ha)
        | some j' => exact ⟨j', rfl⟩
      exact ⟨j', ⟨hj', a, ha, hda, hne⟩,
        mul_le_mul_of_nonneg_left ((hsr i j' hj').2 a ha) (hf i)⟩
  -- pointwise split of the target into the three families
  have hpt : ∀ i j, (if E i j ∧ ((sr i = some j ∧ sc j = some i) ∨
        (sr i ≠ some j ∧ sc j ≠ some i)) then f i * z j else 0) ≤
      (if (E i j ∧ sr i = some j ∧ sc j = some i) then f i * z j else 0)
      + (if (E i j ∧ down i j ∧ sc j ≠ some i) then f i * z j else 0)
      + (if (E i j ∧ ¬ down i j ∧ sr i ≠ some j) then f i * z j else 0) := by
    intro i j
    have ht := mul_nonneg (hf i) (hz j)
    by_cases hd : down i j <;> split_ifs <;> first | linarith | (exfalso; tauto)
  calc _ ≤ ∑ i, ∑ j, ((if (E i j ∧ sr i = some j ∧ sc j = some i) then f i * z j else 0)
      + (if (E i j ∧ down i j ∧ sc j ≠ some i) then f i * z j else 0)
      + (if (E i j ∧ ¬ down i j ∧ sr i ≠ some j) then f i * z j else 0)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))
    _ = (∑ i, ∑ j, if (E i j ∧ sr i = some j ∧ sc j = some i) then f i * z j else 0)
      + (∑ i, ∑ j, if (E i j ∧ down i j ∧ sc j ≠ some i) then f i * z j else 0)
      + (∑ i, ∑ j, if (E i j ∧ ¬ down i j ∧ sr i ≠ some j) then f i * z j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 3 := by linarith

end ForestHeavy

#print axioms ForestHeavy.heavy_edge_bound
