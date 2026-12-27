import Cube.Enumerate

/-! The exact normalization of the incidence statistic. -/

namespace Cube

open Finset Module
open scoped Classical

noncomputable section

variable {E : Type*} [DecidableEq E] {V R A : Finset E}

theorem extension_count (ha : A ⊆ V) (r : ℕ) :
    ((V.powersetCard r).filter (fun R => A ⊆ R)).card ≤
      (V.card - A.card).choose (r - A.card) := by
  rw [← card_sdiff_of_subset ha, ← card_powersetCard]
  apply card_le_card_of_injOn (fun R => R \ A)
  · intro R hr
    obtain ⟨hr', ha'⟩ := mem_filter.mp hr
    obtain ⟨hrv, hcard⟩ := mem_powersetCard.mp hr'
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hrv Subset.rfl,
      by rw [card_sdiff_of_subset ha', hcard]⟩
  · intro R hr S hs he
    dsimp only at he
    rw [← sdiff_union_of_subset (mem_filter.mp hr).2, he,
      sdiff_union_of_subset (mem_filter.mp hs).2]

variable [AddCommGroup E] [Module ℝ E]

theorem dense_indicator (V : Finset E) (t r : ℕ) {R : Finset E}
    (hr : R ∈ V.powersetCard r) :
    ((dense V t R).card : ℝ) =
      ∑ A ∈ dense V t V with A.card ∈ range (r+1), if A ⊆ R then (1 : ℝ) else 0 := by
  rw [sum_boole]
  congr 2
  obtain ⟨hrv, hrc⟩ := mem_powersetCard.mp hr
  ext A
  simp only [mem_filter, mem_dense, mem_independent, mem_range]
  exact ⟨fun ⟨⟨ha, hi⟩, h⟩ =>
    ⟨⟨⟨⟨ha.trans hrv, hi⟩, h⟩, Nat.lt_succ_iff.mpr ((card_le_card ha).trans_eq hrc)⟩, ha⟩,
    fun ⟨⟨⟨⟨_, hi⟩, h⟩, _⟩, ha⟩ => ⟨⟨ha, hi⟩, h⟩⟩

theorem dense_sum {t : ℕ} (p : ℕ → ℝ)
    (hp : ∀ j ≤ finrank ℝ E - 1, ((denseAt V t j).card : ℝ) ≤
      p j * (V.card.choose j : ℝ)) :
    (densePairs V t : ℝ) ≤ (V.card.choose (finrank ℝ E - 1) : ℝ) *
      ∑ j ∈ range (finrank ℝ E - 1 + 1), p j * ((finrank ℝ E - 1).choose j : ℝ) := by
  let r := finrank ℝ E - 1
  let count (A : Finset E) : ℝ :=
    ∑ R ∈ V.powersetCard r, if A ⊆ R then (1 : ℝ) else 0
  have he : (densePairs V t : ℝ) =
      ∑ j ∈ range (r+1), ∑ A ∈ denseAt V t j, count A := by
    unfold densePairs denseAt
    rw [Nat.cast_sum, sum_fiberwise_eq_sum_filter]
    unfold count
    rw [sum_comm]
    exact sum_congr rfl fun R hr => dense_indicator V t r hr
  rw [he, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  let c := (V.card-j).choose (r-j)
  have hc : ∀ A ∈ denseAt V t j, count A ≤ (c : ℝ) := by
    intro A ha
    obtain ⟨ha, hac⟩ := mem_filter.mp ha
    have hu := extension_count (mem_independent.mp (mem_dense.mp ha).1).1 r
    rw [hac] at hu
    unfold count
    rw [sum_boole]
    exact Nat.cast_le.mpr hu
  refine (sum_le_sum hc).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hp j hj') (Nat.cast_nonneg c)).trans ?_
  have hbin : (V.card.choose j : ℝ) * (c : ℝ) =
      (V.card.choose r : ℝ) * (r.choose j : ℝ) := by
    unfold c
    exact_mod_cast (Nat.choose_mul (n := V.card) hj').symm
  rw [mul_assoc, hbin]
  exact le_of_eq (by unfold r; ring)

end
end Cube
