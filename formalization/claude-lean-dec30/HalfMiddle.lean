import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

-- Module HalfMiddle.
--
-- Scope:
-- (1) `involution_middle_count` is the abstract counting lemma behind the
--     "exact middle count" in §15. Take a finite set with integer weights and
--     an involution that preserves the set and reverses the weight. Then
--     2 * #(weight ≥ 0) = #set + #(weight = 0).
-- (2) `middle_words_count` applies it to words of length n in the twelve
--     letters, restricted to the middle degree (2 * total codimension = 5n).
--     The duality is the letterwise map h^i z^a ↔ h^(4-i) z^(1-a), u ↔ uz.
-- (3) The remaining results check exact one-letter data by Finset sums: the
--     letter counts, the link to the 10 neutral pairs plus the two letters u
--     and uz, the centered covariance entries (1/12)[[23,1],[1,2]], the
--     determinant 5/16 and the conditional variance 15/92.
-- Not formalized: the Fourier / local-limit asymptotics sqrt(23/(15 π m)).

namespace HalfMiddle

open Finset

theorem involution_middle_count {α : Type*} (s : Finset α) (σ : α → α) (w : α → ℤ)
    (hs : ∀ x ∈ s, σ x ∈ s) (hinv : ∀ x ∈ s, σ (σ x) = x)
    (hw : ∀ x ∈ s, w (σ x) = - w x) :
    2 * (s.filter (fun x => 0 ≤ w x)).card
      = s.card + (s.filter (fun x => w x = 0)).card := by
  have hAB : (s.filter (fun x => 0 < w x)).card = (s.filter (fun x => w x < 0)).card := by
    apply Finset.card_nbij' σ σ
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
      refine ⟨hs a ha.1, ?_⟩
      rw [hw a ha.1]
      linarith [ha.2]
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
      refine ⟨hs a ha.1, ?_⟩
      rw [hw a ha.1]
      linarith [ha.2]
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha
      exact hinv a ha.1
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha
      exact hinv a ha.1
  have key : 2 * (s.filter (fun x => 0 ≤ w x)).card + (s.filter (fun x => w x < 0)).card
      = s.card + (s.filter (fun x => w x = 0)).card
        + (s.filter (fun x => 0 < w x)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Finset.card_eq_sum_ones s, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> omega
  omega

/-! Letters: index 2*i + a encodes h^i z^a (0 ≤ i ≤ 4, 0 ≤ a ≤ 1); index 10 is u
and index 11 is uz. -/
def codim : Fin 12 → ℤ := ![0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 2, 3]
def weight : Fin 12 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1]
def dual : Fin 12 → Fin 12 := ![9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10]

theorem dual_dual (k : Fin 12) : dual (dual k) = k := by
  fin_cases k <;> rfl

theorem codim_dual (k : Fin 12) : codim (dual k) = 5 - codim k := by
  fin_cases k <;> rfl

theorem weight_dual (k : Fin 12) : weight (dual k) = - weight k := by
  fin_cases k <;> rfl

/-- The ten neutral pairs (i, a). -/
theorem neutral_pairs_card : (range 5 ×ˢ range 2).card = 10 := by
  simp

theorem codim_sum_split :
    ∑ k : Fin 12, codim k
      = (∑ p ∈ range 5 ×ˢ range 2, ((p.1 : ℤ) + p.2)) + 2 + 3 := by
  norm_num [Finset.sum_product, Finset.sum_range_succ, Fin.sum_univ_succ, codim]

theorem codim_sq_sum_split :
    ∑ k : Fin 12, codim k ^ 2
      = (∑ p ∈ range 5 ×ˢ range 2, ((p.1 : ℤ) + p.2) ^ 2) + 2 ^ 2 + 3 ^ 2 := by
  norm_num [Finset.sum_product, Finset.sum_range_succ, Fin.sum_univ_succ, codim]

theorem letters_weight_zero : (univ.filter (fun k : Fin 12 => weight k = 0)).card = 10 := by
  first
    | decide
    | rfl
    | (rw [Finset.card_filter]; simp [Fin.sum_univ_succ, weight, -Finset.sum_boole])

theorem letters_weight_nonneg :
    (univ.filter (fun k : Fin 12 => 0 ≤ weight k)).card = 11 := by
  first
    | decide
    | rfl
    | (rw [Finset.card_filter]; simp [Fin.sum_univ_succ, weight, -Finset.sum_boole])

def meanC : ℚ := (∑ k : Fin 12, (codim k : ℚ)) / 12
def meanW : ℚ := (∑ k : Fin 12, (weight k : ℚ)) / 12
def covCC : ℚ := (∑ k : Fin 12, ((codim k : ℚ) - meanC) ^ 2) / 12
def covCW : ℚ := (∑ k : Fin 12, ((codim k : ℚ) - meanC) * ((weight k : ℚ) - meanW)) / 12
def covWW : ℚ := (∑ k : Fin 12, ((weight k : ℚ) - meanW) ^ 2) / 12

theorem meanC_eq : meanC = 5 / 2 := by
  norm_num [meanC, Fin.sum_univ_succ, codim]

theorem meanW_eq : meanW = 0 := by
  norm_num [meanW, Fin.sum_univ_succ, weight]

theorem covCC_eq : covCC = 23 / 12 := by
  unfold covCC
  rw [meanC_eq]
  norm_num [Fin.sum_univ_succ, codim]

theorem covCW_eq : covCW = 1 / 12 := by
  unfold covCW
  rw [meanC_eq, meanW_eq]
  norm_num [Fin.sum_univ_succ, codim, weight]

theorem covWW_eq : covWW = 2 / 12 := by
  unfold covWW
  rw [meanW_eq]
  norm_num [Fin.sum_univ_succ, weight]

theorem det_eq : covCC * covWW - covCW ^ 2 = 5 / 16 := by
  rw [covCC_eq, covWW_eq, covCW_eq]
  norm_num

theorem condVar_eq : covWW - covCW ^ 2 / covCC = 15 / 92 := by
  rw [covCC_eq, covWW_eq, covCW_eq]
  norm_num

-- Scope: exact one-letter statistics of §15 (covariance (1/12)[[23,1],[1,2]],
-- determinant 5/16, conditional variance 15/92), computed by Finset sums.
theorem covariance_summary :
    meanC = 5 / 2 ∧ meanW = 0 ∧ covCC = 23 / 12 ∧ covCW = 1 / 12 ∧ covWW = 2 / 12 ∧
      covCC * covWW - covCW ^ 2 = 5 / 16 ∧ covWW - covCW ^ 2 / covCC = 15 / 92 :=
  ⟨meanC_eq, meanW_eq, covCC_eq, covCW_eq, covWW_eq, det_eq, condVar_eq⟩

/-- Words of length n in middle degree: 2 * total codimension = 5n. -/
def middleWords (n : ℕ) : Finset (Fin n → Fin 12) :=
  Finset.univ.filter (fun f => 2 * ∑ i, codim (f i) = 5 * (n : ℤ))

def wt {n : ℕ} (f : Fin n → Fin 12) : ℤ := ∑ i, weight (f i)

-- Scope: exact middle count for words. In middle degree,
-- 2 * #(total weight ≥ 0) = #(middle degree) + #(total weight = 0).
theorem middle_words_count (n : ℕ) :
    2 * ((middleWords n).filter (fun f => 0 ≤ wt f)).card
      = (middleWords n).card + ((middleWords n).filter (fun f => wt f = 0)).card := by
  apply involution_middle_count (middleWords n) (fun f i => dual (f i)) wt
  · intro f hf
    simp only [middleWords, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    have h1 : ∑ i, codim (dual (f i)) = 5 * (n : ℤ) - ∑ i, codim (f i) := by
      rw [Finset.sum_congr rfl (fun i _ => codim_dual (f i)), Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h1]
    linarith
  · intro f _
    funext i
    exact dual_dual (f i)
  · intro f _
    show ∑ i, weight (dual (f i)) = -∑ i, weight (f i)
    rw [Finset.sum_congr rfl (fun i _ => weight_dual (f i)), Finset.sum_neg_distrib]

end HalfMiddle

#print axioms HalfMiddle.involution_middle_count
#print axioms HalfMiddle.middle_words_count
#print axioms HalfMiddle.covariance_summary
