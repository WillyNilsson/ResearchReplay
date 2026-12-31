import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QMeanOverlap

Component matching via weighted Jensen for the overlap function
`x_s(w) = sqrt(1 - s + s*w^2)`, `0 ≤ s ≤ 1`, together with the square-root
payoff inequality `sqrt(s*D^2 + (1-s)*d^2) ≥ s*D + (1-s)*d` and its
strictness.  The quantum-information part of the source (realisability of
the flagged mixture by an isometry) is not formalised; only the real
inequalities used there are proved.
-/

namespace QMeanOverlap

/-- The overlap function `x_s(w) = sqrt(1 - s + s w^2)`. -/
noncomputable def xs (s w : ℝ) : ℝ := Real.sqrt (1 - s + s * w ^ 2)

lemma arg_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (w : ℝ) :
    0 ≤ 1 - s + s * w ^ 2 := by
  nlinarith [mul_nonneg hs0 (sq_nonneg w)]

lemma xs_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (w : ℝ) :
    xs s w ^ 2 = 1 - s + s * w ^ 2 :=
  Real.sq_sqrt (arg_nonneg hs0 hs1 w)

lemma key_identity {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (w v : ℝ) :
    (xs s w * xs s v) ^ 2 - (1 - s + s * w * v) ^ 2 = (1 - s) * s * (w - v) ^ 2 := by
  rw [mul_pow, xs_sq hs0 hs1, xs_sq hs0 hs1]
  ring

/-- Supporting line: `x(w) x(v) ≥ 1 - s + s w v`. -/
lemma support {s w v : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    1 - s + s * w * v ≤ xs s w * xs s v := by
  have hP : 0 ≤ xs s w * xs s v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hR : 0 ≤ 1 - s + s * w * v := by
    have := mul_nonneg (mul_nonneg hs0 hw) hv
    linarith
  have hk := key_identity hs0 hs1 w v
  have hd : 0 ≤ (1 - s) * s * (w - v) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hs0) (sq_nonneg _)
  by_contra h
  push_neg at h
  nlinarith

lemma support_eq {s w v : ℝ} (hs0' : 0 < s) (hs1' : s < 1)
    (h : xs s w * xs s v = 1 - s + s * w * v) : w = v := by
  have hk := key_identity hs0'.le hs1'.le w v
  rw [h, sub_self] at hk
  have hpos : 0 < (1 - s) * s := mul_pos (by linarith) hs0'
  have h2 : (w - v) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hk.symm with h1 | h1
    · linarith
    · exact h1
  have h3 : (w - v) * (w - v) = 0 := by linear_combination h2
  have := mul_self_eq_zero.mp h3
  linarith

lemma lower_chain {ι : Type*} (S : Finset ι) (m w : ι → ℝ) {s v : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hm : ∀ j ∈ S, 0 ≤ m j) (hw0 : ∀ j ∈ S, 0 ≤ w j)
    (hv : 0 ≤ v) :
    ∑ j ∈ S, m j * (1 - s + s * w j * v) ≤ ∑ j ∈ S, m j * (xs s (w j) * xs s v) ∧
    ∑ j ∈ S, m j * (1 - s + s * w j * v)
      = (1 - s) * ∑ j ∈ S, m j + s * v * ∑ j ∈ S, m j * w j ∧
    ∑ j ∈ S, m j * (xs s (w j) * xs s v) = (∑ j ∈ S, m j * xs s (w j)) * xs s v := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (support hs0 hs1 (hw0 j hj) hv) (hm j hj))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

-- Scope: component matching (weighted Jensen) for x_s, 0 ≤ s ≤ 1, finite
-- probability distribution m, w_j ∈ [0,1], mean ≥ v ≥ 0, u ≤ x_s(v).
theorem component_matching {ι : Type*} (S : Finset ι) (m w : ι → ℝ) {s v u : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hm : ∀ j ∈ S, 0 ≤ m j) (hsum : ∑ j ∈ S, m j = 1)
    (hw0 : ∀ j ∈ S, 0 ≤ w j) (_hw1 : ∀ j ∈ S, w j ≤ 1) (hv : 0 ≤ v)
    (hmean : v ≤ ∑ j ∈ S, m j * w j) (hu : u ≤ xs s v) :
    u ≤ ∑ j ∈ S, m j * xs s (w j) := by
  have hT0 : 0 ≤ ∑ j ∈ S, m j * xs s (w j) :=
    Finset.sum_nonneg (fun j hj => mul_nonneg (hm j hj) (Real.sqrt_nonneg _))
  obtain ⟨h1, h2, h3⟩ := lower_chain S m w hs0 hs1 hm hw0 hv (v := v)
  rw [hsum, mul_one] at h2
  have hsq := xs_sq hs0 hs1 v
  have hmv : s * v * v ≤ s * v * ∑ j ∈ S, m j * w j :=
    mul_le_mul_of_nonneg_left hmean (mul_nonneg hs0 hv)
  have hchain : xs s v ^ 2 ≤ (∑ j ∈ S, m j * xs s (w j)) * xs s v := by
    nlinarith
  have hx : 0 ≤ xs s v := Real.sqrt_nonneg _
  rcases hx.lt_or_eq with hpos | hzero
  · have : xs s v ≤ ∑ j ∈ S, m j * xs s (w j) := by nlinarith
    linarith
  · linarith

-- Scope: equality case, 0 < s < 1 and u = x_s(v): equality iff every
-- active w_j (m_j ≠ 0) equals v.
theorem component_matching_eq_iff {ι : Type*} (S : Finset ι) (m w : ι → ℝ) {s v u : ℝ}
    (hs0' : 0 < s) (hs1' : s < 1) (hm : ∀ j ∈ S, 0 ≤ m j) (hsum : ∑ j ∈ S, m j = 1)
    (hw0 : ∀ j ∈ S, 0 ≤ w j) (_hw1 : ∀ j ∈ S, w j ≤ 1) (hv : 0 ≤ v)
    (hmean : v ≤ ∑ j ∈ S, m j * w j) (hu : u = xs s v) :
    ∑ j ∈ S, m j * xs s (w j) = u ↔ ∀ j ∈ S, m j ≠ 0 → w j = v := by
  have hs0 := hs0'.le
  have hs1 := hs1'.le
  subst hu
  constructor
  · intro hT j hj hmj
    obtain ⟨h1, h2, h3⟩ := lower_chain S m w hs0 hs1 hm hw0 hv (v := v)
    rw [hsum, mul_one] at h2
    rw [hT] at h3
    have hsq := xs_sq hs0 hs1 v
    have hmv : s * v * v ≤ s * v * ∑ j ∈ S, m j * w j :=
      mul_le_mul_of_nonneg_left hmean (mul_nonneg hs0 hv)
    have e : ∑ j ∈ S, m j * (xs s (w j) * xs s v - (1 - s + s * w j * v))
        = ∑ j ∈ S, m j * (xs s (w j) * xs s v) - ∑ j ∈ S, m j * (1 - s + s * w j * v) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hdiff : ∑ j ∈ S, m j * (xs s (w j) * xs s v - (1 - s + s * w j * v)) = 0 := by
      rw [e]
      nlinarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      mul_nonneg (hm j hj) (sub_nonneg.mpr (support hs0 hs1 (hw0 j hj) hv)))).mp hdiff j hj
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hmj
    · exact support_eq hs0' hs1' (by linarith)
  · intro hall
    have hc : ∀ j ∈ S, m j * xs s (w j) = m j * xs s v := by
      intro j hj
      by_cases h : m j = 0
      · simp [h]
      · rw [hall j hj h]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, hsum, one_mul]

-- Scope: strictness, 0 < s < 1 and u = x_s(v): strict inequality iff some
-- active w_j differs from v.
theorem component_matching_strict_iff {ι : Type*} (S : Finset ι) (m w : ι → ℝ)
    {s v u : ℝ}
    (hs0' : 0 < s) (hs1' : s < 1) (hm : ∀ j ∈ S, 0 ≤ m j) (hsum : ∑ j ∈ S, m j = 1)
    (hw0 : ∀ j ∈ S, 0 ≤ w j) (hw1 : ∀ j ∈ S, w j ≤ 1) (hv : 0 ≤ v)
    (hmean : v ≤ ∑ j ∈ S, m j * w j) (hu : u = xs s v) :
    u < ∑ j ∈ S, m j * xs s (w j) ↔ ∃ j ∈ S, m j ≠ 0 ∧ w j ≠ v := by
  have hle := component_matching S m w hs0'.le hs1'.le hm hsum hw0 hw1 hv hmean (le_of_eq hu)
  have heq := component_matching_eq_iff S m w hs0' hs1' hm hsum hw0 hw1 hv hmean hu
  constructor
  · intro hlt
    by_contra hno
    push_neg at hno
    have := heq.mpr hno
    linarith
  · rintro ⟨j, hj, hmj, hne⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd (heq.mp h.symm j hj hmj) hne

-- Scope: square-root payoff inequality for D, d ≥ 0 and 0 ≤ s ≤ 1.
theorem sqrt_payoff {s D d : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hD : 0 ≤ D) (hd : 0 ≤ d) :
    s * D + (1 - s) * d ≤ Real.sqrt (s * D ^ 2 + (1 - s) * d ^ 2) := by
  have ha : 0 ≤ s * D + (1 - s) * d :=
    add_nonneg (mul_nonneg hs0 hD) (mul_nonneg (by linarith) hd)
  have hid : s * D ^ 2 + (1 - s) * d ^ 2
      = (s * D + (1 - s) * d) ^ 2 + s * (1 - s) * (D - d) ^ 2 := by ring
  have hnn : 0 ≤ s * (1 - s) * (D - d) ^ 2 :=
    mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
  calc s * D + (1 - s) * d = Real.sqrt ((s * D + (1 - s) * d) ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

-- Scope: strictness of the payoff inequality: strict iff 0 < s < 1 and D ≠ d.
theorem sqrt_payoff_strict_iff {s D d : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hD : 0 ≤ D) (hd : 0 ≤ d) :
    s * D + (1 - s) * d < Real.sqrt (s * D ^ 2 + (1 - s) * d ^ 2) ↔
      (0 < s ∧ s < 1 ∧ D ≠ d) := by
  have ha : 0 ≤ s * D + (1 - s) * d :=
    add_nonneg (mul_nonneg hs0 hD) (mul_nonneg (by linarith) hd)
  have hid : s * D ^ 2 + (1 - s) * d ^ 2
      = (s * D + (1 - s) * d) ^ 2 + s * (1 - s) * (D - d) ^ 2 := by ring
  constructor
  · intro h
    by_contra hc
    have key : s * (1 - s) * (D - d) ^ 2 = 0 := by
      rcases lt_or_eq_of_le hs0 with h0 | h0
      · rcases lt_or_eq_of_le hs1 with h1 | h1
        · have hDd : D = d := by
            by_contra hne
            exact hc ⟨h0, h1, hne⟩
          rw [hDd]; ring
        · rw [h1]; ring
      · rw [← h0]; ring
    rw [hid, key, add_zero, Real.sqrt_sq ha] at h
    exact lt_irrefl _ h
  · rintro ⟨h0, h1, hne⟩
    have hsqpos : 0 < (D - d) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
    have hpos : 0 < s * (1 - s) * (D - d) ^ 2 :=
      mul_pos (mul_pos h0 (by linarith)) hsqpos
    calc s * D + (1 - s) * d = Real.sqrt ((s * D + (1 - s) * d) ^ 2) :=
          (Real.sqrt_sq ha).symm
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

end QMeanOverlap

#print axioms QMeanOverlap.component_matching
#print axioms QMeanOverlap.component_matching_eq_iff
#print axioms QMeanOverlap.component_matching_strict_iff
#print axioms QMeanOverlap.sqrt_payoff
#print axioms QMeanOverlap.sqrt_payoff_strict_iff
