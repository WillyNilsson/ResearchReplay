import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SuffixThird: the elementary lower estimate (9) for the third moment (§6)

Notation (abstracted from the manuscript):
* `a = ∑ g_j` (negative parts), `b = ∑ p_j` (positive parts), `D = a - b`;
* `S = Spos + Sneg` with `Spos = ∑ p_j^2`, `Sneg = ∑ g_j^2`;
* `T = Tpos - Tneg` with `Tpos = ∑ p_j^3 ≥ 0`, `Tneg = ∑ g_j^3`
  (this is `∑ x_j^3` since `p_j g_j = 0`);
* `H = max g_j`.

The decomposition, the Cauchy bound `b^2 ≤ n * Spos`, `H^2 ≤ S`,
`Sneg ≤ H * a`, and `16 H ≤ 7 n` (from (8)) are taken as hypotheses.
The staircase estimate is proved separately below (`staircase`) as a
finite-sum lemma.

The precise definition of `B_n` lies outside the excerpt.  We isolate it
as the hypothesis that `B` dominates `4D^2 + 8T + (31/32) n S + (2/3) S`;
then (9) follows from the proved core inequality.
-/

namespace SuffixThird

open Finset

/-- `6 ∑_{q=0}^{H} q^2 = H(H+1)(2H+1)`. -/
lemma sum_sq (H : ℕ) :
    6 * ∑ q ∈ Finset.range (H + 1), ((q : ℝ)) ^ 2 = (H : ℝ) * (H + 1) * (2 * H + 1) := by
  induction H with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `4 ∑_{q=0}^{H} q^3 = H^2 (H+1)^2`. -/
lemma sum_cube (H : ℕ) :
    4 * ∑ q ∈ Finset.range (H + 1), ((q : ℝ)) ^ 3 = (H : ℝ) ^ 2 * (H + 1) ^ 2 := by
  induction H with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `12 ∑_{q=0}^{H} (H - q) q^2 = H^4 - H^2`. -/
lemma staircase_closed (H : ℕ) :
    12 * ∑ q ∈ Finset.range (H + 1), ((H : ℝ) - q) * (q : ℝ) ^ 2
      = (H : ℝ) ^ 4 - (H : ℝ) ^ 2 := by
  have hsplit : ∑ q ∈ Finset.range (H + 1), ((H : ℝ) - q) * (q : ℝ) ^ 2
      = (H : ℝ) * ∑ q ∈ Finset.range (H + 1), (q : ℝ) ^ 2
        - ∑ q ∈ Finset.range (H + 1), (q : ℝ) ^ 3 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hsplit]
  have hA := sum_sq H
  have hC := sum_cube H
  linear_combination (2 * (H : ℝ)) * hA - 3 * hC

/-- Staircase estimate.  Inputs: a finite index set `s`, values `g j ∈ [0, H]`
for `j ∈ s`, and indices `e q ∈ s` (`q < H`) with `g (e q) = q + 1`, i.e. the
values `1, …, H` all occur.  Conclusion:
`8 (H ∑ g^2 - ∑ g^3) = 8 ∑ (H - g_j) g_j^2 ≥ (2/3)(H^4 - H^2)`. -/
theorem staircase {ι : Type*} (s : Finset ι) (g : ι → ℝ) (H : ℕ)
    (hgH : ∀ j ∈ s, g j ≤ H)
    (e : ℕ → ι) (he_mem : ∀ q ∈ Finset.range H, e q ∈ s)
    (he_val : ∀ q ∈ Finset.range H, g (e q) = (q : ℝ) + 1) :
    8 * ((H : ℝ) * ∑ j ∈ s, g j ^ 2 - ∑ j ∈ s, g j ^ 3)
      ≥ 2 / 3 * ((H : ℝ) ^ 4 - (H : ℝ) ^ 2) := by
  classical
  have hinj : ∀ x ∈ Finset.range H, ∀ y ∈ Finset.range H, e x = e y → x = y := by
    intro x hx y hy hxy
    have h1 := he_val x hx
    have h2 := he_val y hy
    rw [hxy] at h1
    have : (x : ℝ) = y := by linarith
    exact_mod_cast this
  have key : ∑ q ∈ Finset.range H, ((H : ℝ) - ((q : ℝ) + 1)) * ((q : ℝ) + 1) ^ 2
      ≤ ∑ j ∈ s, ((H : ℝ) - g j) * g j ^ 2 := by
    have h1 : ∑ q ∈ Finset.range H, ((H : ℝ) - ((q : ℝ) + 1)) * ((q : ℝ) + 1) ^ 2
        = ∑ j ∈ (Finset.range H).image e, ((H : ℝ) - g j) * g j ^ 2 := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro q hq
      rw [he_val q hq]
    rw [h1]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨q, hq, rfl⟩ := hj
      exact he_mem q hq
    · intro j hj _
      exact mul_nonneg (sub_nonneg.mpr (hgH j hj)) (sq_nonneg _)
  have hshift : ∑ q ∈ Finset.range H, ((H : ℝ) - ((q : ℝ) + 1)) * ((q : ℝ) + 1) ^ 2
      = ∑ q ∈ Finset.range (H + 1), ((H : ℝ) - q) * (q : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  have hsum : ∑ j ∈ s, ((H : ℝ) - g j) * g j ^ 2
      = (H : ℝ) * ∑ j ∈ s, g j ^ 2 - ∑ j ∈ s, g j ^ 3 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← hsum]
  have closed := staircase_closed H
  linarith [key, hshift, closed]

/-- Core inequality of §6:
`4D^2 + 8T + (21/8) n S ≥ (3/2)(a - (2/3)H^2)^2 - (2/3)H^2`. -/
theorem third_moment_core (n a b H S Spos Sneg T Tpos Tneg D : ℝ)
    (hH : 0 ≤ H) (hD : D = a - b) (hS : S = Spos + Sneg) (hT : T = Tpos - Tneg)
    (hTpos : 0 ≤ Tpos) (hSneg0 : 0 ≤ Sneg)
    (hCS : b ^ 2 ≤ n * Spos)
    (hstair : 8 * (H * Sneg - Tneg) ≥ 2 / 3 * (H ^ 4 - H ^ 2))
    (hSneg : Sneg ≤ H * a) (hn : 16 * H ≤ 7 * n) :
    4 * D ^ 2 + 8 * T + 21 / 8 * n * S ≥ 3 / 2 * (a - 2 / 3 * H ^ 2) ^ 2 - 2 / 3 * H ^ 2 := by
  have h1 : 0 ≤ (21 / 8 * n - 6 * H) * Sneg := mul_nonneg (by linarith) hSneg0
  have h2 : 0 ≤ H * (H * a - Sneg) := mul_nonneg hH (by linarith)
  have h3 : 4 * (a - b) ^ 2 + 21 / 8 * b ^ 2 ≥ 3 / 2 * a ^ 2 := by
    nlinarith [sq_nonneg (a - 8 / 5 * b), sq_nonneg b]
  rw [hD, hS, hT]
  nlinarith [h1, h2, h3, hCS, hstair, hTpos]

/-- Consequence: `4D^2 + 8T + (21/8) n S ≥ -(2/3) S`, using `H^2 ≤ S`. -/
theorem third_moment_lower (n a b H S Spos Sneg T Tpos Tneg D : ℝ)
    (hH : 0 ≤ H) (hD : D = a - b) (hS : S = Spos + Sneg) (hT : T = Tpos - Tneg)
    (hTpos : 0 ≤ Tpos) (hSneg0 : 0 ≤ Sneg)
    (hCS : b ^ 2 ≤ n * Spos)
    (hstair : 8 * (H * Sneg - Tneg) ≥ 2 / 3 * (H ^ 4 - H ^ 2))
    (hSneg : Sneg ≤ H * a) (hn : 16 * H ≤ 7 * n) (hHS : H ^ 2 ≤ S) :
    4 * D ^ 2 + 8 * T + 21 / 8 * n * S ≥ -(2 / 3) * S := by
  have hc := third_moment_core n a b H S Spos Sneg T Tpos Tneg D hH hD hS hT hTpos
    hSneg0 hCS hstair hSneg hn
  have h4 : 0 ≤ 3 / 2 * (a - 2 / 3 * H ^ 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

/-- Estimate (9): `B ≥ -(53/32) n S`.  Scope: the definition of `B_n` is
outside the excerpt; it is isolated as the hypothesis `hB` that `B`
dominates `4D^2 + 8T + (31/32) n S + (2/3) S`. -/
theorem estimate_nine (n a b H S Spos Sneg T Tpos Tneg D B : ℝ)
    (hH : 0 ≤ H) (hD : D = a - b) (hS : S = Spos + Sneg) (hT : T = Tpos - Tneg)
    (hTpos : 0 ≤ Tpos) (hSneg0 : 0 ≤ Sneg)
    (hCS : b ^ 2 ≤ n * Spos)
    (hstair : 8 * (H * Sneg - Tneg) ≥ 2 / 3 * (H ^ 4 - H ^ 2))
    (hSneg : Sneg ≤ H * a) (hn : 16 * H ≤ 7 * n) (hHS : H ^ 2 ≤ S)
    (hB : 4 * D ^ 2 + 8 * T + 31 / 32 * n * S + 2 / 3 * S ≤ B) :
    B ≥ -(53 / 32) * n * S := by
  have hl := third_moment_lower n a b H S Spos Sneg T Tpos Tneg D hH hD hS hT hTpos
    hSneg0 hCS hstair hSneg hn hHS
  linarith

/-- One-step estimate on `S` from an upper bound `B ≤ U` (division-free):
`53 n S ≥ -32 U`. -/
theorem one_step (n a b H S Spos Sneg T Tpos Tneg D B U : ℝ)
    (hH : 0 ≤ H) (hD : D = a - b) (hS : S = Spos + Sneg) (hT : T = Tpos - Tneg)
    (hTpos : 0 ≤ Tpos) (hSneg0 : 0 ≤ Sneg)
    (hCS : b ^ 2 ≤ n * Spos)
    (hstair : 8 * (H * Sneg - Tneg) ≥ 2 / 3 * (H ^ 4 - H ^ 2))
    (hSneg : Sneg ≤ H * a) (hn : 16 * H ≤ 7 * n) (hHS : H ^ 2 ≤ S)
    (hB : 4 * D ^ 2 + 8 * T + 31 / 32 * n * S + 2 / 3 * S ≤ B)
    (hU : B ≤ U) :
    53 * (n * S) ≥ -(32 * U) := by
  have h9 := estimate_nine n a b H S Spos Sneg T Tpos Tneg D B hH hD hS hT hTpos
    hSneg0 hCS hstair hSneg hn hHS hB
  nlinarith

end SuffixThird

-- Scope: finite staircase sum lemma (values 1..H occur among g_j ∈ [0,H]).
#print axioms SuffixThird.staircase
-- Scope: core algebraic inequality of §6 from the stated inputs.
#print axioms SuffixThird.third_moment_core
-- Scope: estimate (9), with the definition of B_n isolated as hypothesis hB.
#print axioms SuffixThird.estimate_nine
-- Scope: one-step division-free bound on n*S from an upper bound on B.
#print axioms SuffixThird.one_step
