import Cube.Plan

/-! Disjointness by unordered site pairs gives the sharp bound of Theorem C. -/

namespace Cube.Chord

open Finset Module
noncomputable section

variable {M I J : Type*} [Fintype M] [Fintype I] [Fintype J]

/-- Every unordered pair is used by at most one plan. -/
def Separate (p : J → M → M → ℝ) : Prop :=
  ∀ i j x y, (0 < p i x y ∨ 0 < p i y x) → (0 < p j x y ∨ 0 < p j y x) → i = j

variable {W : Submodule ℝ (EuclideanSpace ℝ M)} {v : J → W} {p : J → M → M → ℝ}

lemma per_pair (b : OrthonormalBasis I ℝ W) (hp : ∀ i, Plan (v i).val (p i))
    (hs : Separate p) (x y : M) :
    ∑ i, (bill b (p i) x y + bill b (p i) y x) ≤ energy b x y := by
  by_cases he : ∃ i, 0 < p i x y ∨ 0 < p i y x
  · obtain ⟨i, hi⟩ := he
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · rcases hi with h|h
      · rw [bill, if_pos h, bill, if_neg ((hp i).one_way h), add_zero]
      · rw [bill, if_neg ((hp i).one_way h), bill, if_pos h, zero_add, energy_symm b y x]
    · intro j _ hn
      have ha : ¬ 0 < p j x y := fun h => hn (hs j i x y (.inl h) hi)
      have hb : ¬ 0 < p j y x := fun h => hn (hs j i x y (.inr h) hi)
      rw [bill, if_neg ha, bill, if_neg hb, add_zero]
  · push Not at he
    rw [sum_eq_zero]
    · exact energy_nonneg b x y
    · intro i _
      rw [bill, if_neg (not_lt.mpr (he i).1), bill, if_neg (not_lt.mpr (he i).2), add_zero]

omit [Fintype J] in
lemma both (b : OrthonormalBasis I ℝ W) (hv : ∀ i, v i ≠ 0)
    (hp : ∀ i, Plan (v i).val (p i)) (i : J) :
    4 ≤ ∑ x, ∑ y, (bill b (p i) x y + bill b (p i) y x) := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => bill b (p i) y x)]
  linarith [(hp i).consume b (v i) (hv i)]

/-- Any family of nonzero weight vectors in a d-dimensional space on p sites,
admitting direct transport plans with disjoint unordered supports, has size at most pd/2.
No optimality, choice of metric or normalization is needed. -/
theorem count (hv : ∀ i, v i ≠ 0) (hp : ∀ i, Plan (v i).val (p i)) (hs : Separate p) :
    2 * Fintype.card J ≤ Fintype.card M * finrank ℝ W := by
  let b := stdOrthonormalBasis ℝ W
  have h : 4 * (Fintype.card J : ℝ) ≤
      2 * (Fintype.card M : ℝ) * (finrank ℝ W : ℝ) := by
    calc
      _ = ∑ _ : J, (4 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i, ∑ x, ∑ y, (bill b (p i) x y + bill b (p i) y x) :=
        sum_le_sum fun i _ => both b hv hp i
      _ = ∑ x, ∑ y, ∑ i, (bill b (p i) x y + bill b (p i) y x) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ x, ∑ y, energy b x y :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => per_pair b hp hs x y
      _ ≤ _ := by simpa only [Fintype.card_fin] using total b
  have h' : (2 : ℝ) * Fintype.card J ≤ (Fintype.card M : ℝ) * finrank ℝ W := by
    linarith
  exact_mod_cast h'

end
end Cube.Chord
