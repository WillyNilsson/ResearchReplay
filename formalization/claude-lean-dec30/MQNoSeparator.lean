import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Module MQNoSeparator: finite, combinatorial core of the "finite criterion" (Lemma `cone`).
-- Scope: the closed-cone and strict-separation steps of the manuscript are NOT formalized.
-- The cone is represented only through the test functions `T i` (for example the
-- one-dimensional arrays e ↦ |h_i - h_j|^2), and "w nonpositive on the cone" is replaced
-- by "w nonpositive on every test". We prove the single-edge bounds l ≤ u and that no
-- such w strictly separates the box [l, u]. In fact it cannot even be strictly positive
-- at the single box point chosen in the proof.

namespace MQNoSeparator

open Finset

variable {E ι : Type*} [Fintype E]

/-- Lower indicator array: 1 on long edges, 0 otherwise. -/
def lowerInd (Long : E → Prop) [DecidablePred Long] (e : E) : ℝ :=
  if Long e then 1 else 0

/-- The hypothesis of the finite criterion: every probability `a` supported on long edges,
dominated by `b ≥ 0` on every test, satisfies `∑ b * u ≥ 1`. -/
def Hyp (Long : E → Prop) (T : ι → E → ℝ) (u : E → ℝ) : Prop :=
  ∀ a b : E → ℝ, (∀ e, 0 ≤ a e) → (∀ e, 0 ≤ b e) → ∑ e, a e = 1 →
    (∀ e, ¬ Long e → a e = 0) →
    (∀ i, ∑ e, a e * T i e ≤ ∑ e, b e * T i e) → 1 ≤ ∑ e, b e * u e

/-- Positive part. -/
def pp (x : ℝ) : ℝ := max x 0
/-- Negative part. -/
def np (x : ℝ) : ℝ := max (-x) 0

lemma pp_nonneg (x : ℝ) : 0 ≤ pp x := le_max_right _ _
lemma np_nonneg (x : ℝ) : 0 ≤ np x := le_max_right _ _

lemma pp_sub_np (x : ℝ) : pp x - np x = x := by
  unfold pp np
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -x ≤ 0)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -x)]; ring

/-- Single-edge lower bounds (tests `a = b = 𝟙_{e₀}`). -/
theorem single_edge {Long : E → Prop} [DecidableEq E] {T : ι → E → ℝ} {u : E → ℝ}
    (hH : Hyp Long T u) (e₀ : E) (he : Long e₀) : 1 ≤ u e₀ := by
  have h := hH (fun e => if e = e₀ then 1 else 0) (fun e => if e = e₀ then 1 else 0)
    (by intro e; split_ifs <;> norm_num) (by intro e; split_ifs <;> norm_num)
    (by simp)
    (by
      intro e he'
      split_ifs with h
      · subst h; exact absurd he he'
      · rfl)
    (fun i => le_refl _)
  simpa using h

theorem lower_le_upper {Long : E → Prop} [DecidablePred Long] {T : ι → E → ℝ}
    {u : E → ℝ} (hu : ∀ e, 0 ≤ u e) (hH : Hyp Long T u) (e : E) :
    lowerInd Long e ≤ u e := by
  classical
  unfold lowerInd
  split_ifs with h
  · exact single_edge hH e h
  · exact hu e

-- Principal theorem: no signed vector `w`, nonpositive on all tests, is a strict
-- separator of the box [lowerInd, u] (positive on every point of the box).
theorem no_separator {Long : E → Prop} [DecidablePred Long] {T : ι → E → ℝ}
    {u : E → ℝ} (hT : ∀ i e, 0 ≤ T i e) (hu : ∀ e, 0 ≤ u e) (hH : Hyp Long T u) :
    ¬ ∃ w : E → ℝ, (∀ i, ∑ e, w e * T i e ≤ 0) ∧
      ∀ z : E → ℝ, (∀ e, lowerInd Long e ≤ z e ∧ z e ≤ u e) → 0 < ∑ e, w e * z e := by
  rintro ⟨w, hwT, hsep⟩
  have hl0 : ∀ e, 0 ≤ lowerInd Long e := by
    intro e; unfold lowerInd; split_ifs <;> norm_num
  have hl1 : ∀ e, lowerInd Long e ≤ 1 := by
    intro e; unfold lowerInd; split_ifs <;> norm_num
  have hlu := lower_le_upper hu hH
  have hz : ∀ e, lowerInd Long e ≤ (if 0 ≤ w e then lowerInd Long e else u e) ∧
      (if 0 ≤ w e then lowerInd Long e else u e) ≤ u e := by
    intro e
    split_ifs
    · exact ⟨le_rfl, hlu e⟩
    · exact ⟨hlu e, le_rfl⟩
  have hpos : 0 < ∑ e, w e * (if 0 ≤ w e then lowerInd Long e else u e) := hsep _ hz
  have key : ∀ e, w e * (if 0 ≤ w e then lowerInd Long e else u e)
      = pp (w e) * lowerInd Long e - np (w e) * u e := by
    intro e
    unfold pp np
    split_ifs with h
    · rw [max_eq_left h, max_eq_right (by linarith : -w e ≤ 0)]; ring
    · have h' : w e < 0 := not_le.mp h
      rw [max_eq_right h'.le, max_eq_left (by linarith : 0 ≤ -w e)]; ring
  rw [Finset.sum_congr rfl (fun e _ => key e), Finset.sum_sub_distrib] at hpos
  set s := ∑ e, pp (w e) * lowerInd Long e with hs_def
  set N := ∑ e, np (w e) * u e with hN_def
  have hN : 0 ≤ N := Finset.sum_nonneg (fun e _ => mul_nonneg (np_nonneg _) (hu e))
  have hs : 0 < s := by linarith
  have hlt : N < s := by linarith
  have hsinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  have h1 := hH (fun e => pp (w e) * lowerInd Long e / s) (fun e => np (w e) / s)
    (fun e => div_nonneg (mul_nonneg (pp_nonneg _) (hl0 e)) hs.le)
    (fun e => div_nonneg (np_nonneg _) hs.le)
    (by
      have hD : ∀ e, pp (w e) * lowerInd Long e / s
          = (pp (w e) * lowerInd Long e) * s⁻¹ := by
        intro e; rw [div_eq_mul_inv]
      rw [Finset.sum_congr rfl (fun e _ => hD e), ← Finset.sum_mul]
      exact mul_inv_cancel₀ hs.ne')
    (by
      intro e he
      simp [lowerInd, he])
    (by
      intro i
      have hA : ∀ e, pp (w e) * lowerInd Long e / s * T i e
          = (pp (w e) * lowerInd Long e * T i e) * s⁻¹ := by
        intro e; rw [div_eq_mul_inv]; ring
      have hB : ∀ e, np (w e) / s * T i e = (np (w e) * T i e) * s⁻¹ := by
        intro e; rw [div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl (fun e _ => hA e), Finset.sum_congr rfl (fun e _ => hB e),
        ← Finset.sum_mul, ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hsinv
      have hstep1 : ∑ e, pp (w e) * lowerInd Long e * T i e ≤ ∑ e, pp (w e) * T i e := by
        apply Finset.sum_le_sum
        intro e _
        calc pp (w e) * lowerInd Long e * T i e
            = (pp (w e) * T i e) * lowerInd Long e := by ring
          _ ≤ (pp (w e) * T i e) * 1 :=
              mul_le_mul_of_nonneg_left (hl1 e) (mul_nonneg (pp_nonneg _) (hT i e))
          _ = pp (w e) * T i e := by ring
      have hw : ∀ e, w e * T i e = pp (w e) * T i e - np (w e) * T i e := by
        intro e
        rw [← sub_mul, pp_sub_np]
      have h2 := hwT i
      rw [Finset.sum_congr rfl (fun e _ => hw e), Finset.sum_sub_distrib] at h2
      linarith)
  have hC : ∀ e, np (w e) / s * u e = (np (w e) * u e) * s⁻¹ := by
    intro e; rw [div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl (fun e _ => hC e), ← Finset.sum_mul] at h1
  have h3 : N * s⁻¹ < s * s⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hs)
  rw [mul_inv_cancel₀ hs.ne'] at h3
  linarith

end MQNoSeparator

#print axioms MQNoSeparator.single_edge
#print axioms MQNoSeparator.no_separator
