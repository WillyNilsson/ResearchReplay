import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# QFourClassical

Finite-channel identities for three-input row-stochastic matrices.

* `mu W = ∑_j min_x W x j` (the common column mass).
* `mu` cannot decrease under stochastic postprocessing (`mu_mono`).
* Three-message experiment: message `i` (uniform) is encoded as the
  uniform mixture of the two inputs `x ≠ i`. The best success over
  (randomised) decoders is `(3 - mu W)/6`. It is attained by an explicit
  deterministic decoder choosing a column-minimising row, with ties
  broken in a fixed order (`best_success`).
* Strict obstruction: a strict decrease of `mu` between two times forbids
  any stochastic postprocessing linking them, and strictly increases the
  best success (`family_obstruction`).

The analytic fact that `mu (W_t)` strictly decreases on `[0, 1/128]` for
the specific path of the manuscript is NOT proved here; it enters only as
the explicit hypothesis `hdec` of `family_obstruction`.
Nonemptiness of the output alphabet is not needed for these statements.
-/

noncomputable section

namespace QFourClassical

open Finset

variable {β γ : Type*} [Fintype β] [Fintype γ]

/-- Row-stochastic matrix. -/
def IsStoch {α δ : Type*} [Fintype δ] (W : α → δ → ℝ) : Prop :=
  (∀ x y, 0 ≤ W x y) ∧ ∀ x, ∑ y, W x y = 1

/-- Column minimum over the three inputs. -/
def colMin (W : Fin 3 → β → ℝ) (j : β) : ℝ := min (W 0 j) (min (W 1 j) (W 2 j))

/-- The common mass `µ(W)`. -/
def mu (W : Fin 3 → β → ℝ) : ℝ := ∑ j, colMin W j

/-- Postprocessing `W K`. -/
def post (W : Fin 3 → β → ℝ) (K : β → γ → ℝ) : Fin 3 → γ → ℝ :=
  fun x k => ∑ j, W x j * K j k

lemma colMin_le (W : Fin 3 → β → ℝ) (j : β) (x : Fin 3) : colMin W j ≤ W x j := by
  unfold colMin
  fin_cases x
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

lemma le_colMin (W : Fin 3 → β → ℝ) (j : β) (c : ℝ) (h : ∀ x, c ≤ W x j) :
    c ≤ colMin W j :=
  le_min (h 0) (le_min (h 1) (h 2))

/-- `µ` cannot decrease under stochastic postprocessing. -/
theorem mu_mono (W : Fin 3 → β → ℝ) (K : β → γ → ℝ) (hK : IsStoch K) :
    mu W ≤ mu (post W K) := by
  have h1 : mu W = ∑ k, ∑ j, colMin W j * K j k := by
    rw [Finset.sum_comm]
    unfold mu
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.mul_sum, hK.2 j, mul_one]
  rw [h1]
  unfold mu
  refine Finset.sum_le_sum (fun k _ => ?_)
  apply le_colMin
  intro x
  unfold post
  exact Finset.sum_le_sum
    (fun j _ => mul_le_mul_of_nonneg_right (colMin_le W j x) (hK.1 j k))

/-- Encoding: message `i` is the uniform mixture of the inputs `x ≠ i`. -/
def enc (i x : Fin 3) : ℝ := if x = i then 0 else 1 / 2

/-- Column sum. -/
def colSum (W : Fin 3 → β → ℝ) (j : β) : ℝ := W 0 j + W 1 j + W 2 j

/-- Success probability of decoder `D` (row-stochastic from outputs to messages). -/
def succ (W : Fin 3 → β → ℝ) (D : β → Fin 3 → ℝ) : ℝ :=
  (1 / 3) * ∑ i : Fin 3, ∑ j, (∑ x, enc i x * W x j) * D j i

lemma enc_sum (W : Fin 3 → β → ℝ) (i : Fin 3) (j : β) :
    ∑ x, enc i x * W x j = (colSum W j - W i j) / 2 := by
  rw [Fin.sum_univ_three]
  unfold enc colSum
  fin_cases i <;> simp <;> ring

lemma succ_eq (W : Fin 3 → β → ℝ) (D : β → Fin 3 → ℝ) :
    succ W D = (1 / 6) * ∑ i : Fin 3, ∑ j, (colSum W j - W i j) * D j i := by
  unfold succ
  simp only [enc_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma colSum_total (W : Fin 3 → β → ℝ) (hW : IsStoch W) : ∑ j, colSum W j = 3 := by
  unfold colSum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hW.2 0, hW.2 1, hW.2 2]
  norm_num

/-- Explicit column-minimising row; ties broken in the order 0, 1, 2. -/
def argminIdx (W : Fin 3 → β → ℝ) (j : β) : Fin 3 :=
  if W 0 j ≤ W 1 j ∧ W 0 j ≤ W 2 j then 0 else if W 1 j ≤ W 2 j then 1 else 2

lemma argmin_spec (W : Fin 3 → β → ℝ) (j : β) : W (argminIdx W j) j = colMin W j := by
  unfold argminIdx colMin
  split_ifs with h1 h2
  · exact (min_eq_left (le_min h1.1 h1.2)).symm
  · have h10 : W 1 j ≤ W 0 j := by
      by_contra hc
      exact h1 ⟨(not_le.mp hc).le, le_trans (not_le.mp hc).le h2⟩
    rw [min_eq_left h2, min_eq_right h10]
  · have h21 : W 2 j < W 1 j := not_le.mp h2
    have h20 : W 2 j ≤ W 0 j := by
      by_contra hc
      have h02 := not_le.mp hc
      exact h1 ⟨by linarith, h02.le⟩
    rw [min_eq_right h21.le, min_eq_right h20]

/-- The optimal deterministic decoder. -/
def argD (W : Fin 3 → β → ℝ) (j : β) (i : Fin 3) : ℝ :=
  if i = argminIdx W j then 1 else 0

lemma argD_stoch (W : Fin 3 → β → ℝ) : IsStoch (argD W) := by
  refine ⟨fun j i => ?_, fun j => ?_⟩
  · unfold argD
    split_ifs <;> norm_num
  · unfold argD
    simp

theorem succ_le (W : Fin 3 → β → ℝ) (hW : IsStoch W) (D : β → Fin 3 → ℝ)
    (hD : IsStoch D) : succ W D ≤ (3 - mu W) / 6 := by
  rw [succ_eq]
  have hS := colSum_total W hW
  have hcol : ∀ j, ∑ i, (colSum W j - W i j) * D j i ≤ colSum W j - colMin W j := by
    intro j
    calc ∑ i, (colSum W j - W i j) * D j i
        ≤ ∑ i, (colSum W j - colMin W j) * D j i :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_right (by linarith [colMin_le W j i]) (hD.1 j i))
      _ = colSum W j - colMin W j := by rw [← Finset.mul_sum, hD.2 j, mul_one]
  have h2 : ∑ i : Fin 3, ∑ j, (colSum W j - W i j) * D j i ≤ 3 - mu W := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i : Fin 3, (colSum W j - W i j) * D j i
        ≤ ∑ j, (colSum W j - colMin W j) := Finset.sum_le_sum (fun j _ => hcol j)
      _ = 3 - mu W := by
          unfold mu
          rw [Finset.sum_sub_distrib, hS]
  linarith

theorem succ_opt (W : Fin 3 → β → ℝ) (hW : IsStoch W) :
    succ W (argD W) = (3 - mu W) / 6 := by
  have hS := colSum_total W hW
  have hcol : ∀ j, ∑ i, (colSum W j - W i j) * argD W j i = colSum W j - colMin W j := by
    intro j
    rw [← argmin_spec W j]
    unfold argD
    simp
  rw [succ_eq, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun j _ => hcol j)]
  unfold mu
  rw [Finset.sum_sub_distrib, hS]
  ring

-- Scope: best success over all stochastic decoders equals (3 - µ(W))/6,
-- attained by the explicit tie-breaking decoder `argD W`.
theorem best_success (W : Fin 3 → β → ℝ) (hW : IsStoch W) :
    (∀ D : β → Fin 3 → ℝ, IsStoch D → succ W D ≤ (3 - mu W) / 6) ∧
    (IsStoch (argD W) ∧ succ W (argD W) = (3 - mu W) / 6) :=
  ⟨fun D hD => succ_le W hW D hD, argD_stoch W, succ_opt W hW⟩

/-- Strict obstruction for two channels. -/
theorem no_post_of_mu_lt (Ws : Fin 3 → β → ℝ) (Wt : Fin 3 → γ → ℝ)
    (h : mu Wt < mu Ws) : ¬ ∃ K : β → γ → ℝ, IsStoch K ∧ Wt = post Ws K := by
  rintro ⟨K, hK, rfl⟩
  exact absurd (mu_mono Ws K hK) (not_le.mpr h)

-- Scope: for any family of channels on which µ strictly decreases (the
-- analytic decrease along the manuscript's path is an explicit hypothesis),
-- no stochastic postprocessing links an earlier time to a later one, and the
-- optimal three-message success is strictly increasing.
theorem family_obstruction (W : ℝ → Fin 3 → β → ℝ) (hW : ∀ t, IsStoch (W t))
    (I : Set ℝ) (hdec : ∀ s ∈ I, ∀ t ∈ I, s < t → mu (W t) < mu (W s)) :
    ∀ s ∈ I, ∀ t ∈ I, s < t →
      (¬ ∃ K : β → β → ℝ, IsStoch K ∧ W t = post (W s) K) ∧
      succ (W s) (argD (W s)) < succ (W t) (argD (W t)) := by
  intro s hs t ht hst
  have h := hdec s hs t ht hst
  refine ⟨no_post_of_mu_lt (W s) (W t) h, ?_⟩
  rw [succ_opt (W s) (hW s), succ_opt (W t) (hW t)]
  linarith

end QFourClassical

#print axioms QFourClassical.mu_mono
#print axioms QFourClassical.best_success
#print axioms QFourClassical.family_obstruction
