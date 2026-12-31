import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQFeedback: removal of regular feedback (finite scalar version)

Scope and modelling choices:

* `feedback_scalar` is the sharp elementary Cauchy estimate.
  Its hypothesis is `a² + b² ≤ (r b + (1-r) M)²`, where
  `a = ‖T - T_r‖_F`, `b = ‖Z - Z_r‖_F` and `M = ‖[T;Z]‖_F`.
  Its conclusion is `(1+r) a² ≤ (1-r) M²`. This is the squared and
  sqrt-free form of `√(1-r²) a + r b ≤ √(a²+b²) ≤ r b + (1-r) M`.
* `feedback_eps` gives the epsilon bound near `r = 1`, uniformly in `b`.
  It is the scalar content of `T_r → T`.
* `elimination_strict` eliminates the signed regular blocks at the
  norm-squared level. The matrix and Neumann-series background is
  outside the scope. It is isolated as precise hypotheses:
  - the pointwise absolute estimate `|y_signed i| ≤ y i`, where `y` is
    the output of the positive system;
  - contractivity of the positive block matrix of `r K₀`,
    `‖y‖² + ‖z‖² ≤ r² (‖x‖² + ‖|R| z‖²)`;
  - contractivity of `|R|`, `‖|R| z‖² ≤ ‖z‖²`.
  Here `w` plays the role of `|R| z`, and squared Euclidean norms are
  written as finite sums of squares.
-/

namespace MQFeedback

open Finset

/-- Sharp elementary Cauchy estimate: from `0<r<1` and
`a²+b² ≤ (r b + (1-r) M)²` we get `(1+r) a² ≤ (1-r) M²`. -/
theorem feedback_scalar (r a b M : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (h : a ^ 2 + b ^ 2 ≤ (r * b + (1 - r) * M) ^ 2) :
    (1 + r) * a ^ 2 ≤ (1 - r) * M ^ 2 := by
  have hexp : (r * b + (1 - r) * M) ^ 2
      = r ^ 2 * b ^ 2 + 2 * r * b * ((1 - r) * M) + ((1 - r) * M) ^ 2 := by ring
  have h1 : a ^ 2 + (1 - r ^ 2) * b ^ 2 - 2 * r * b * ((1 - r) * M)
      - ((1 - r) * M) ^ 2 ≤ 0 := by
    rw [hexp] at h
    nlinarith [h]
  have h2 : (1 - r ^ 2) * a ^ 2 - ((1 - r) * M) ^ 2
      = (1 - r ^ 2) * (a ^ 2 + (1 - r ^ 2) * b ^ 2 - 2 * r * b * ((1 - r) * M)
          - ((1 - r) * M) ^ 2)
        - (r * ((1 - r) * M) - (1 - r ^ 2) * b) ^ 2 := by ring
  have h3 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h1 h3
  have h4 : (1 - r ^ 2) * a ^ 2 ≤ ((1 - r) * M) ^ 2 := by
    nlinarith [h5, h2, sq_nonneg (r * ((1 - r) * M) - (1 - r ^ 2) * b)]
  have h6 : (1 - r) * ((1 + r) * a ^ 2) ≤ (1 - r) * ((1 - r) * M ^ 2) := by
    have e1 : (1 - r) * ((1 + r) * a ^ 2) = (1 - r ^ 2) * a ^ 2 := by ring
    have e2 : (1 - r) * ((1 - r) * M ^ 2) = ((1 - r) * M) ^ 2 := by ring
    rw [e1, e2]
    exact h4
  exact le_of_mul_le_mul_left h6 (by linarith)

/-- Epsilon bound near `1`: for each `ε > 0` there is `δ > 0` such that
`1-δ < r < 1` forces `a ≤ ε`, uniformly in `b`. This is the scalar form
of `T_r → T`. -/
theorem feedback_eps (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ r a b : ℝ, 0 < r → r < 1 → 1 - δ < r → 0 ≤ a → 0 ≤ b →
      a ^ 2 + b ^ 2 ≤ (r * b + (1 - r) * M) ^ 2 → a ≤ ε := by
  have hpos : (0 : ℝ) < M ^ 2 + 1 := by nlinarith [sq_nonneg M]
  have hε2 : (0 : ℝ) < ε ^ 2 := by nlinarith
  refine ⟨ε ^ 2 / (M ^ 2 + 1), div_pos hε2 hpos, ?_⟩
  intro r a b hr0 hr1 hrδ ha hb h
  have hmain := feedback_scalar r a b M hr0 hr1 ha hb hM h
  have hδe : ε ^ 2 / (M ^ 2 + 1) * (M ^ 2 + 1) = ε ^ 2 :=
    div_mul_cancel₀ _ (ne_of_gt hpos)
  have hδpos : 0 < ε ^ 2 / (M ^ 2 + 1) := div_pos hε2 hpos
  have hle1 : (1 - r) * M ^ 2 ≤ ε ^ 2 / (M ^ 2 + 1) * M ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg M)
  have ha2 : a ^ 2 ≤ (1 + r) * a ^ 2 := by nlinarith [sq_nonneg a]
  have hfin : a ^ 2 ≤ ε ^ 2 := by nlinarith
  nlinarith

/-- Elimination of the signed regular blocks at the norm-squared level.
The pointwise absolute estimates, the block contractivity of `r K₀` and
the contractivity of `|R|` together give `‖y_signed‖² ≤ r² ‖x‖²` with
`r² < 1`, so a strict contraction remains. -/
theorem elimination_strict {m p k : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (x : Fin m → ℝ) (ys y : Fin p → ℝ) (z w : Fin k → ℝ)
    (hpt : ∀ i, |ys i| ≤ y i)
    (hblock : ∑ i, y i ^ 2 + ∑ j, z j ^ 2 ≤ r ^ 2 * (∑ i, x i ^ 2 + ∑ j, w j ^ 2))
    (hreg : ∑ j, w j ^ 2 ≤ ∑ j, z j ^ 2) :
    ∑ i, ys i ^ 2 ≤ r ^ 2 * ∑ i, x i ^ 2 ∧ r ^ 2 < 1 := by
  have hs : ∑ i, ys i ^ 2 ≤ ∑ i, y i ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have h := hpt i
    have h0 := abs_nonneg (ys i)
    nlinarith [sq_abs (ys i),
      mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ y i + |ys i|)]
  have hz : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (z j))
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hw : r ^ 2 * ∑ j, w j ^ 2 ≤ r ^ 2 * ∑ j, z j ^ 2 :=
    mul_le_mul_of_nonneg_left hreg (sq_nonneg r)
  have hz2 : 0 ≤ (1 - r ^ 2) * ∑ j, z j ^ 2 := mul_nonneg (by linarith) hz
  refine ⟨?_, hr2⟩
  nlinarith [hw, hz2, hs, hblock]

-- Scope: sharp scalar Cauchy estimate (squared, sqrt-free form).
#print axioms MQFeedback.feedback_scalar
-- Scope: epsilon bound near r = 1, uniform in b.
#print axioms MQFeedback.feedback_eps
-- Scope: norm-squared elimination of the signed regular blocks, under the isolated hypotheses.
#print axioms MQFeedback.elimination_strict

end MQFeedback
