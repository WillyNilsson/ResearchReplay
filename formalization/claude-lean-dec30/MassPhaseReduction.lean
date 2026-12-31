import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MassPhaseReduction

Numerical core of the dimension-two phase dichotomy in the source excerpt
(`bound.tex`, lines 242–269).

The categorical input is not formalized. It consists of the Euler-form bound
`|h⁰ - h¹| ≤ K * M`, Serre duality `h¹(U,F) = h⁰(F, TU[1])` and Lemma `self`.
Those facts enter here only as numerical hypotheses on real numbers
`h0, h1, h2`.

What is proved:
* `large_sum_forces_both`: a large sum forces both degrees to be nonzero.
* `forward_phase_step`: for `x < 1/2`, `cos (π x) ≥ c`.
* `reverse_phase_step`: for `x ≥ 1/2` and `x < y ≤ 1`, we get
  `0 < y - x < 1/2` and `cos (π (y - x)) ≥ c`.
* `equal_phase_estimate`: the equal-phase linear bound.
* `phase_dichotomy`: the combined statement.
-/

namespace MassPhaseReduction

open Real

/-- Euler step: if `|h0 - h1| ≤ K*M` and `h0 + h1 > K*M`, then both are positive. -/
theorem large_sum_forces_both {h0 h1 K M : ℝ} (h0n : 0 ≤ h0) (h1n : 0 ≤ h1)
    (he : |h0 - h1| ≤ K * M) (hl : K * M < h0 + h1) : 0 < h0 ∧ 0 < h1 := by
  obtain ⟨a, b⟩ := abs_le.mp he
  constructor
  · by_contra hn
    have := not_lt.mp hn
    linarith
  · by_contra hn
    have := not_lt.mp hn
    linarith

/-- Forward case: if `0 < x < 1/2` and `c ≤ |cos (π x)|`, then `c ≤ cos (π x)`. -/
theorem forward_phase_step {x c : ℝ} (hx0 : 0 < x) (hhalf : x < 1 / 2)
    (hcos : c ≤ |Real.cos (π * x)|) : c ≤ Real.cos (π * x) := by
  have hpos : 0 < Real.cos (π * x) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  rw [abs_of_pos hpos] at hcos
  exact hcos

/-- Reverse case: for `0 < x < 1` with `x` not below `1/2` and `c ≤ |cos (π x)|`
with `c > 0`, every `y` with `x < y ≤ 1` satisfies `0 < y - x < 1/2` and
`c ≤ cos (π (y - x))`. -/
theorem reverse_phase_step {x y c : ℝ} (hc : 0 < c) (hx1 : x < 1)
    (hcos : c ≤ |Real.cos (π * x)|) (hhalf : ¬ x < 1 / 2)
    (hxy : x < y) (hy : y ≤ 1) :
    0 < y - x ∧ y - x < 1 / 2 ∧ c ≤ Real.cos (π * (y - x)) := by
  have hx2 : 1 / 2 < x := by
    rcases lt_or_eq_of_le (not_lt.mp hhalf) with h | h
    · exact h
    · exfalso
      rw [← h] at hcos
      have e : π * (1 / 2 : ℝ) = π / 2 := by ring
      rw [e, Real.cos_pi_div_two, abs_zero] at hcos
      linarith
  have hneg : Real.cos (π * x) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  rw [abs_of_neg hneg] at hcos
  have hmono : Real.cos (π * (1 - x)) ≤ Real.cos (π * (y - x)) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (by linarith)
    · nlinarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  have hrefl : Real.cos (π * (1 - x)) = - Real.cos (π * x) := by
    rw [show π * (1 - x) = π - π * x by ring, Real.cos_sub, Real.cos_pi, Real.sin_pi]
    ring
  refine ⟨by linarith, by linarith, ?_⟩
  linarith

/-- Equal-phase estimate: with `0 ≤ h0, h2 ≤ B` and `|h0 - h1 + h2| ≤ K*M`,
and with `M ≥ μ > 0`, the total is bounded linearly in `M`. -/
theorem equal_phase_estimate {h0 h1 h2 B K M μ : ℝ}
    (h0n : 0 ≤ h0) (h0B : h0 ≤ B) (h2B : h2 ≤ B)
    (he : |h0 - h1 + h2| ≤ K * M) (hμ : 0 < μ) (hM : μ ≤ M) :
    h0 + h1 + h2 ≤ (K + 4 * B / μ) * M := by
  obtain ⟨a, b⟩ := abs_le.mp he
  have hB : 0 ≤ B := le_trans h0n h0B
  have key : 4 * B ≤ 4 * B / μ * M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    nlinarith
  have expand : (K + 4 * B / μ) * M = K * M + 4 * B / μ * M := by ring
  rw [expand]
  linarith

/-- Combined dimension-two phase dichotomy (numerical form).
Scope: the categorical input enters only as the hypotheses on `h0, h1`.
The conclusion is that both degrees are positive. If `x < 1/2`, the
degree-zero angle bound holds. Otherwise every `y` with `x < y ≤ 1` gives the
reverse-map gap `0 < y - x < 1/2` with cosine at least `c`. -/
theorem phase_dichotomy {x c h0 h1 K M : ℝ} (hc : 0 < c) (hx0 : 0 < x) (hx1 : x < 1)
    (hcos : c ≤ |Real.cos (π * x)|) (h0n : 0 ≤ h0) (h1n : 0 ≤ h1)
    (he : |h0 - h1| ≤ K * M) (hl : K * M < h0 + h1) :
    0 < h0 ∧ 0 < h1 ∧
    (x < 1 / 2 → c ≤ Real.cos (π * x)) ∧
    (¬ x < 1 / 2 → ∀ y : ℝ, x < y → y ≤ 1 →
        0 < y - x ∧ y - x < 1 / 2 ∧ c ≤ Real.cos (π * (y - x))) := by
  obtain ⟨p0, p1⟩ := large_sum_forces_both h0n h1n he hl
  refine ⟨p0, p1, ?_, ?_⟩
  · intro h
    exact forward_phase_step hx0 h hcos
  · intro h y hxy hy
    exact reverse_phase_step hc hx1 hcos h hxy hy

end MassPhaseReduction

#print axioms MassPhaseReduction.phase_dichotomy
#print axioms MassPhaseReduction.equal_phase_estimate
#print axioms MassPhaseReduction.reverse_phase_step
