import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GowersProfile

Quantitative skeleton of the lemma "Small binary defect" (`go:close`).

Profiles are vectors `Fin n → ℝ`. Squared Euclidean norms are written as
finite sums. All statements are exact inequalities with explicit error
parameters. Each "→ 0" statement of the manuscript follows from them.

The analytic inputs are not formalized. These are Jensen's inequality,
the subadditivity of `σ_m`, and the combinatorial interval-counting step.
They enter only as the numerical hypotheses below.
-/

namespace GowersProfile

open Finset

/-- Scope: parallelogram step. If `‖a‖² ≤ 1`, `‖b‖² ≤ 1` and
`‖a+b‖² ≥ 4 - ε`, then `‖a-b‖² ≤ ε`. Positivity of the profiles is not
needed, so this is a slightly stronger statement. -/
theorem near_max_sum_dist {n : ℕ} (a b : Fin n → ℝ) (ε : ℝ)
    (ha : ∑ i, a i ^ 2 ≤ 1) (hb : ∑ i, b i ^ 2 ≤ 1)
    (hx : 4 - ε ≤ ∑ i, (a i + b i) ^ 2) :
    ∑ i, (a i - b i) ^ 2 ≤ ε := by
  have h : ∑ i, (a i + b i) ^ 2 + ∑ i, (a i - b i) ^ 2
      = 2 * ∑ i, a i ^ 2 + 2 * ∑ i, b i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

/-- Scope: slack bound. If `0 ≤ y ≤ z` holds coordinatewise, then
`‖z - y‖² ≤ ‖z‖² - ‖y‖²`. -/
theorem slack_sq {n : ℕ} (y z : Fin n → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hyz : ∀ i, y i ≤ z i) :
    ∑ i, (z i - y i) ^ 2 ≤ ∑ i, z i ^ 2 - ∑ i, y i ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h1 := hy i
  have h2 := hyz i
  nlinarith [mul_nonneg h1 (sub_nonneg.mpr h2)]

/-- Scope: level-zero step. Suppose the combined level-zero value is
`max s t`. Suppose it is within `δ` of `s + t`, and `|s - t| ≤ η`.
Then both entries are at most `δ + η`. -/
theorem level_zero_small (s t δ η : ℝ)
    (hd : |s + t - max s t| ≤ δ) (he : |s - t| ≤ η) :
    s ≤ δ + η ∧ t ≤ δ + η := by
  have e1 := abs_le.mp he
  rcases le_total s t with h | h
  · rw [max_eq_right h] at hd
    have d1 := abs_le.mp hd
    constructor <;> linarith [d1.2, e1.1]
  · rw [max_eq_left h] at hd
    have d1 := abs_le.mp hd
    constructor <;> linarith [d1.2, e1.2]

/-- Scope: finite induction for the increments.
`f l`, `g l` play the role of `σ_{2^l}(u_p)` and `σ_{2^l}(u_q)`, with
`f 0 = g 0 = 1`. Assume the increments are nonnegative, differ by at most
`η`, and their minimum is at most `δ`. Then every increment is at most
`δ + η`, and `1 ≤ f N, g N ≤ 1 + N (δ + η)` for all `N`. -/
theorem increments_vanish (f g : ℕ → ℝ) (δ η : ℝ)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hf : ∀ l, 0 ≤ f (l + 1) - f l) (hg : ∀ l, 0 ≤ g (l + 1) - g l)
    (hc : ∀ l, |(f (l + 1) - f l) - (g (l + 1) - g l)| ≤ η)
    (hm : ∀ l, min (f (l + 1) - f l) (g (l + 1) - g l) ≤ δ) :
    ∀ N : ℕ, (1 ≤ f N ∧ f N ≤ 1 + N * (δ + η)) ∧
      (1 ≤ g N ∧ g N ≤ 1 + N * (δ + η)) := by
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hc 0)
  have step : ∀ l, f (l + 1) - f l ≤ δ + η ∧ g (l + 1) - g l ≤ δ + η := by
    intro l
    have h1 := abs_le.mp (hc l)
    have hm' := hm l
    rcases le_total (f (l + 1) - f l) (g (l + 1) - g l) with h | h
    · rw [min_eq_left h] at hm'
      constructor <;> linarith [h1.1]
    · rw [min_eq_right h] at hm'
      constructor <;> linarith [h1.2]
  intro N
  induction N with
  | zero => simp [hf0, hg0]
  | succ k ih =>
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := ih
    have s := step k
    have p1 := hf k
    have p2 := hg k
    have e : ((k : ℝ) + 1) * (δ + η) = (k : ℝ) * (δ + η) + (δ + η) := by ring
    push_cast
    refine ⟨⟨by linarith, by linarith [s.1]⟩, ⟨by linarith, by linarith [s.2]⟩⟩

end GowersProfile

#print axioms GowersProfile.near_max_sum_dist
#print axioms GowersProfile.slack_sq
#print axioms GowersProfile.level_zero_small
#print axioms GowersProfile.increments_vanish
