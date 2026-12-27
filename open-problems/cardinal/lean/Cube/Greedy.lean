import Mathlib.Data.Nat.Choose.Bounds
import Cube.Minor
import Cube.Fresh

/-! A short witness when many sparse vectors pass all the tests. -/

namespace Cube.Table

open Finset
open scoped Classical

noncomputable section

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  {T : R → Row C} {Z W : Finset (C → ℝ)} {d t : ℕ}

def thin (T : R → Row C) (d : ℕ) := (candidates T).filter fun z => (supp z).card ≤ d

omit [DecidableEq C] in
theorem full.covered {I : Type*} (ht : full T) (hz : Z ⊆ candidates T)
    (S : Finset I) (J : I → Finset C) (hJ : ∀ i ∈ S, (J i).card ≤ d)
    (hc : ∀ z ∈ Z, ∃ i ∈ S, supp z ⊆ J i) :
    Z.card ≤ S.card * 2^d := by
  let G (i : I) := (candidates T).filter fun z => supp z ⊆ J i
  have hsub : Z ⊆ S.biUnion G := by
    intro z h
    obtain ⟨i, hi, hs⟩ := hc z h
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hz h, hs⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => (ht.candidates_on (J i)).trans
    (Nat.pow_le_pow_right (by decide) (hJ i hi))

omit [DecidableEq C] in
theorem full.thin_bound (ht : full T) (d : ℕ) :
    (thin T d).card ≤ (Fintype.card C + 1)^d * 2^d := by
  let e := min d (Fintype.card C)
  let S := (univ : Finset C).powersetCard e
  have h : (thin T d).card ≤ S.card * 2^d := by
    refine ht.covered (filter_subset _ _) S id (fun i hi => ?_) (fun z hz => ?_)
    · exact (mem_powersetCard.mp hi).2.trans_le (min_le_left _ _)
    · have he : (supp z).card ≤ e := le_min (mem_filter.mp hz).2 (card_le_univ _)
      obtain ⟨J, hj, hu, hc⟩ := exists_subsuperset_card_eq (subset_univ (supp z))
        he (by simp [e])
      exact ⟨J, mem_powersetCard.mpr ⟨hu, hc⟩, hj⟩
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [show S = _ from rfl, card_powersetCard, card_univ]
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (by omega) (min_le_left _ _)))

omit [Fintype R] [DecidableEq R] in
theorem core_card (h : ∀ z ∈ W, (supp z).card ≤ d) :
    (core W).card ≤ W.card * d := by
  unfold core
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact card_biUnion_le.trans (sum_le_sum h)

/-- Without a fresh pair, all supports fit in the old core and one more index. -/
theorem full.fresh_pair (ht : full T) (hz : Z ⊆ candidates T)
    (hg : (Fintype.card C + 1) * 2^((core W).card + 1) < Z.card) :
    ∃ z ∈ Z, ∃ i ∈ supp z, ∃ j ∈ supp z, i ≠ j ∧ i ∉ core W ∧ j ∉ core W := by
  let J : Option C → Finset C
    | none => core W
    | some i => insert i (core W)
  by_contra hn
  apply hg.not_ge
  have he : (univ : Finset (Option C)).card = Fintype.card C + 1 := by simp
  rw [← he]
  refine ht.covered hz univ J ?_ ?_
  · rintro (_|i) _
    · exact Nat.le_succ _
    · exact card_insert_le _ _
  · intro z hz'
    by_cases h : supp z ⊆ core W
    · exact ⟨none, mem_univ _, h⟩
    · obtain ⟨i, hi, hi'⟩ := not_subset.mp h
      refine ⟨some i, mem_univ _, fun j hj => ?_⟩
      by_cases he : j = i
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (by
          by_contra hj'
          exact hn ⟨z, hz', i, hi, j, hj, Ne.symm he, hi', hj'⟩)

theorem full.greedy (ht : full T) (hz : Z ⊆ thin T d)
    (hg : (Fintype.card C + 1) * 2^(t*d+1) < Z.card) :
    ∃ W ⊆ Z, W.card = t ∧
      ((allowed W).card : ℝ) ≤ (3/4 : ℝ)^t * 2^(Fintype.card C) := by
  induction t with
  | zero =>
    refine ⟨∅, empty_subset _, rfl, ?_⟩
    simp [allowed]
  | succ t ih =>
    obtain ⟨W, hw, hcard, hpass⟩ := ih (lt_of_le_of_lt (by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.succ_mul]
      omega) hg)
    have hcore : (core W).card ≤ t*d := by
      rw [← hcard]
      exact core_card fun z hu => (mem_filter.mp (hz (hw hu))).2
    have hu : (Fintype.card C + 1) * 2 ^ ((core W).card + 1) < Z.card := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)) hg
      rw [Nat.succ_mul]
      omega
    obtain ⟨z, hz', i, hi, j, hj, hne, hi', hj'⟩ :=
      ht.fresh_pair (hz.trans (filter_subset _ _)) hu
    have hzW : z ∉ W := fun h => hi' (mem_biUnion.mpr ⟨z, h, hi⟩)
    have hl : 4 * ((allowed (insert z W)).card : ℝ) ≤ 3 * ((allowed W).card : ℝ) := by
      exact_mod_cast fresh_count hi hj hne hi' hj'
    refine ⟨insert z W, insert_subset hz' hw, by rw [card_insert_of_notMem hzW, hcard], ?_⟩
    rw [pow_succ]
    linarith

end
end Cube.Table
