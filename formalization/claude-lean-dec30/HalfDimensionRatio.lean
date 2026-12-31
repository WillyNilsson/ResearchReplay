import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HalfDimensionRatio

Scalar part of the dimension gap (Sections 11–12 of the manuscript).

Unconditional scalar implications (proved here):
* each of the three alternatives (12), (14), (15) with index `q ≠ 1` forces
  `d/h ≤ 1/2 + K/√M` with the explicit constant `K = C + C/c`;
* hence a ratio exceeding `1/2 + K/√M` forces alternative (15) with `q = 1`;
* asymptotic form: if `√M_n · (d_n/h_n - 1/2)` is unbounded above, then the
  index is one, and under the exact index-one hypothesis `d_n = h_n` for all `n`.

Missing geometric inputs (isolated as hypotheses, NOT proved here):
* that the geometry falls into exactly one of the three alternatives, with the
  bounds (12), (14), (15) holding uniformly in the degree (this needs the atom
  estimate, the Gaussian/tubular-neighbourhood estimate, and (5),(7),(13));
* the exact index-one statement "`q = 1` gives equality in every degree".

Encoding of the alternative: `kind = 0` is the gap case (12) (`U ≠ V`),
`kind = 1` is the positive-dimensional case (14) with `ℓ = dim G - dim K`,
`kind = 2` is the finite-index case (15) with `q = [G:K]`.
-/

namespace HalfDimensionRatio

/-- The quantitative bound on the ratio `r = d/h` at size `M` in the chosen case. -/
def Holds (C c M r : ℝ) (kind ℓ q : ℕ) : Prop :=
  (kind = 0 → r ≤ C * Real.exp (-(c * M))) ∧
  (kind = 1 → 1 ≤ ℓ ∧ r ≤ C / (Real.sqrt M) ^ ℓ) ∧
  (kind = 2 → 1 ≤ q ∧ r ≤ 1 / (q : ℝ) + C * Real.exp (-(c * M))) ∧
  kind ≤ 2

lemma one_le_pow_of_one_le {s : ℝ} (hs : 1 ≤ s) (k : ℕ) : 1 ≤ s ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    nlinarith

lemma div_le_div_left' {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (h : a ≤ b) :
    C / b ≤ C / a := by
  rw [div_eq_mul_one_div C b, div_eq_mul_one_div C a]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ha h) hC

lemma exp_bound {c M : ℝ} (hc : 0 < c) (hM : 1 ≤ M) :
    Real.exp (-(c * M)) ≤ (1 / c) / Real.sqrt M := by
  have hs1 : 1 ≤ Real.sqrt M := by
    have := Real.sqrt_le_sqrt hM
    rwa [Real.sqrt_one] at this
  have hsM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
  have hsle : Real.sqrt M ≤ M := by nlinarith
  have hcs : c * Real.sqrt M ≤ c * M := mul_le_mul_of_nonneg_left hsle hc.le
  have hpos : 0 < c * Real.sqrt M := mul_pos hc (by linarith)
  rw [Real.exp_neg, inv_eq_one_div, div_div]
  exact one_div_le_one_div_of_le hpos (by linarith [Real.add_one_le_exp (c * M)])

lemma exp_term_bound {C c M : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hM : 1 ≤ M) :
    C * Real.exp (-(c * M)) ≤ (C / c) / Real.sqrt M := by
  have h := mul_le_mul_of_nonneg_left (exp_bound hc hM) hC
  have he : C * ((1 / c) / Real.sqrt M) = (C / c) / Real.sqrt M := by ring
  linarith

-- Scope: finite quantitative dimension test. In every alternative except
-- index one, the ratio is at most `1/2 + K/√M` with `K = C + C/c`.
theorem finite_dimension_test {C c M r : ℝ} {kind ℓ q : ℕ}
    (hC : 0 ≤ C) (hc : 0 < c) (hM : 1 ≤ M) (h : Holds C c M r kind ℓ q)
    (hk : ¬ (kind = 2 ∧ q = 1)) :
    r ≤ 1 / 2 + (C + C / c) / Real.sqrt M := by
  have hs1 : 1 ≤ Real.sqrt M := by
    have := Real.sqrt_le_sqrt hM
    rwa [Real.sqrt_one] at this
  have hs0 : 0 < Real.sqrt M := by linarith
  have hA : 0 ≤ C / Real.sqrt M := div_nonneg hC hs0.le
  have hB : 0 ≤ (C / c) / Real.sqrt M := div_nonneg (div_nonneg hC hc.le) hs0.le
  have hsplit : (C + C / c) / Real.sqrt M = C / Real.sqrt M + (C / c) / Real.sqrt M :=
    add_div _ _ _
  rw [hsplit]
  have hE := exp_term_bound hC hc hM
  obtain ⟨h0, h1, h2, hle⟩ := h
  have hcases : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hcases with e | e | e
  · have hr := h0 e
    linarith
  · obtain ⟨hl, hr⟩ := h1 e
    obtain ⟨j, hj⟩ : ∃ j, ℓ = j + 1 := ⟨ℓ - 1, by omega⟩
    rw [hj] at hr
    have hpow : Real.sqrt M ≤ Real.sqrt M ^ (j + 1) := by
      rw [pow_succ]
      have := one_le_pow_of_one_le hs1 j
      nlinarith
    have := div_le_div_left' hC hs0 hpow
    linarith
  · obtain ⟨hq, hr⟩ := h2 e
    have hq1 : q ≠ 1 := fun e1 => hk ⟨e, e1⟩
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
      have : 2 ≤ q := by omega
      exact_mod_cast this
    have hinv : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith

-- Scope: contrapositive form of the test: an excess over `1/2 + K/√M`
-- forces alternative (15) with index one.
theorem excess_forces_index_one {C c M r : ℝ} {kind ℓ q : ℕ}
    (hC : 0 ≤ C) (hc : 0 < c) (hM : 1 ≤ M) (h : Holds C c M r kind ℓ q)
    (hex : 1 / 2 + (C + C / c) / Real.sqrt M < r) :
    kind = 2 ∧ q = 1 := by
  by_contra hk
  have := finite_dimension_test hC hc hM h hk
  linarith

-- Scope: asymptotic corollary. The alternative (kind, ℓ, q) is fixed by the
-- geometry, the bounds hold uniformly in `n` (geometric input, hypothesis
-- `hHolds`), and `hexact` is the exact index-one assumption. If
-- `√M_n · (d_n/h_n - 1/2)` is unbounded above, the index is one and
-- `d_n = h_n` for all `n`.
theorem asymptotic_index_one {C c : ℝ} {kind ℓ q : ℕ} (M : ℕ → ℝ) (d h : ℕ → ℕ)
    (hC : 0 ≤ C) (hc : 0 < c) (hM : ∀ n, 1 ≤ M n)
    (hHolds : ∀ n, Holds C c (M n) ((d n : ℝ) / (h n : ℝ)) kind ℓ q)
    (hunb : ∀ B : ℝ, ∃ n, B < Real.sqrt (M n) * ((d n : ℝ) / (h n : ℝ) - 1 / 2))
    (hexact : kind = 2 ∧ q = 1 → ∀ n, d n = h n) :
    (kind = 2 ∧ q = 1) ∧ ∀ n, d n = h n := by
  have hk : kind = 2 ∧ q = 1 := by
    by_contra hk
    obtain ⟨n, hn⟩ := hunb (C + C / c)
    have ht := finite_dimension_test hC hc (hM n) (hHolds n) hk
    have hs1 : 1 ≤ Real.sqrt (M n) := by
      have := Real.sqrt_le_sqrt (hM n)
      rwa [Real.sqrt_one] at this
    have hs0 : 0 < Real.sqrt (M n) := by linarith
    have h1 : (d n : ℝ) / (h n : ℝ) - 1 / 2 ≤ (C + C / c) / Real.sqrt (M n) := by
      linarith
    have h2 : ((d n : ℝ) / (h n : ℝ) - 1 / 2) * Real.sqrt (M n) ≤ C + C / c :=
      (le_div_iff₀ hs0).mp h1
    have h3 : Real.sqrt (M n) * ((d n : ℝ) / (h n : ℝ) - 1 / 2)
        = ((d n : ℝ) / (h n : ℝ) - 1 / 2) * Real.sqrt (M n) := mul_comm _ _
    linarith
  exact ⟨hk, hexact hk⟩

end HalfDimensionRatio

#print axioms HalfDimensionRatio.finite_dimension_test
#print axioms HalfDimensionRatio.excess_forces_index_one
#print axioms HalfDimensionRatio.asymptotic_index_one
