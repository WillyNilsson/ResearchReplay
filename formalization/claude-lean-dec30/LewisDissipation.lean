import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Hellinger entropy dissipation (Lewis, Lemma `nl:entropy`, finite part)

We prove
* the scalar inequality `4 (√a - √b)^2 ≤ (a - b)(log a - log b)` for `a, b > 0`;
* for symmetric nonnegative weights `B`, positive `μ` (the measure `π` of the paper),
  positive `P`, and any `D` satisfying the backward equation
  `μ i * D i l = ∑ j, B i j * (P j l - P i l)`, the entropy production identity
  `-∑ᵢₗ μᵢ Dᵢₗ (log (Pᵢₗ/μₗ) + 1) = ½ ∑ᵢⱼₗ Bᵢⱼ (Pᵢₗ - Pⱼₗ)(log Pᵢₗ - log Pⱼₗ)`
  and the lower bound `≥ 2 ∑ᵢⱼₗ Bᵢⱼ (√Pᵢₗ - √Pⱼₗ)^2`.

Connectivity of the graph is not needed for this finite algebraic statement;
positivity of `P` (which in the paper follows from connectivity) is assumed directly.
-/

namespace LewisDissipation

open Finset

lemma core {t r : ℝ} (hr : 0 < r) (ht : 1 ≤ t) :
    4 * (t * r - r) ^ 2 ≤ ((t * r) ^ 2 - r ^ 2) * (Real.log ((t * r) ^ 2) - Real.log (r ^ 2)) := by
  have ht0 : 0 < t := by linarith
  have hlog : Real.log ((t * r) ^ 2) - Real.log (r ^ 2) = 2 * Real.log t := by
    rw [Real.log_pow, Real.log_pow, Real.log_mul ht0.ne' hr.ne']
    push_cast
    ring
  have hx : 0 ≤ t - 1 := by linarith
  have h1 := Real.le_log_one_add_of_nonneg hx
  rw [show 1 + (t - 1) = t by ring, show t - 1 + 2 = t + 1 by ring] at h1
  have hq : 2 * (t - 1) / (t + 1) * (t + 1) = 2 * (t - 1) :=
    div_mul_cancel₀ _ (by linarith)
  have hnn : 0 ≤ (t * r) ^ 2 - r ^ 2 := by
    have e : (t * r) ^ 2 - r ^ 2 = r ^ 2 * (t ^ 2 - 1) := by ring
    rw [e]
    exact mul_nonneg (sq_nonneg r) (by nlinarith)
  rw [hlog]
  have h2 : ((t * r) ^ 2 - r ^ 2) * (2 * (2 * (t - 1) / (t + 1)))
      ≤ ((t * r) ^ 2 - r ^ 2) * (2 * Real.log t) := by
    apply mul_le_mul_of_nonneg_left _ hnn
    linarith
  have h3 : ((t * r) ^ 2 - r ^ 2) * (2 * (2 * (t - 1) / (t + 1))) = 4 * (t * r - r) ^ 2 := by
    linear_combination (2 * r ^ 2 * (t - 1)) * hq
  linarith

lemma ge_case {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    4 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b) := by
  have ha0 : 0 ≤ a := by linarith
  have hr : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hrs : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hab
  have ht : 1 ≤ Real.sqrt a / Real.sqrt b := by
    rw [le_div_iff₀ hr]; linarith
  have key := core hr ht
  rw [div_mul_cancel₀ _ hr.ne', Real.sq_sqrt ha0, Real.sq_sqrt hb.le] at key
  exact key

-- Scope: the sharp scalar inequality 4(√a-√b)² ≤ (a-b)(log a - log b) for a,b > 0.
theorem four_sqrt_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total b a with hab | hab
  · exact ge_case hb hab
  · have h := ge_case ha hab
    have e1 : (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt b - Real.sqrt a) ^ 2 := by ring
    have e2 : (a - b) * (Real.log a - Real.log b) = (b - a) * (Real.log b - Real.log a) := by
      ring
    rw [e1, e2]
    exact h

variable {ι : Type*} [Fintype ι]

-- Scope: finite entropy production identity and factor-four Hellinger lower bound,
-- using only the backward equation for D (μ plays the role of π).
theorem entropy_dissipation
    (B : ι → ι → ℝ) (hBsym : ∀ i j, B i j = B j i) (hBnn : ∀ i j, 0 ≤ B i j)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (P : ι → ι → ℝ) (hP : ∀ i l, 0 < P i l)
    (D : ι → ι → ℝ) (hD : ∀ i l, μ i * D i l = ∑ j, B i j * (P j l - P i l)) :
    -(∑ i, ∑ l, μ i * D i l * (Real.log (P i l / μ l) + 1))
        = (1 / 2) * ∑ i, ∑ j, ∑ l,
            B i j * (P i l - P j l) * (Real.log (P i l) - Real.log (P j l)) ∧
    2 * ∑ i, ∑ j, ∑ l, B i j * (Real.sqrt (P i l) - Real.sqrt (P j l)) ^ 2
        ≤ -(∑ i, ∑ l, μ i * D i l * (Real.log (P i l / μ l) + 1)) := by
  have hA : ∑ i, ∑ l, μ i * D i l * (Real.log (P i l / μ l) + 1)
      = ∑ i, ∑ j, ∑ l, B i j * (P j l - P i l) * (Real.log (P i l) - Real.log (μ l) + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [hD i l, Real.log_div (hP i l).ne' (hμ l).ne', Finset.sum_mul]
  have hswap : ∑ i, ∑ j, ∑ l, B i j * (P j l - P i l) * (Real.log (P i l) - Real.log (μ l) + 1)
      = ∑ i, ∑ j, ∑ l, B j i * (P i l - P j l) * (Real.log (P j l) - Real.log (μ l) + 1) :=
    Finset.sum_comm
  have hcomb : ∑ i, ∑ j, ∑ l, B i j * (P j l - P i l) * (Real.log (P i l) - Real.log (μ l) + 1)
      + ∑ i, ∑ j, ∑ l, B j i * (P i l - P j l) * (Real.log (P j l) - Real.log (μ l) + 1)
      = -∑ i, ∑ j, ∑ l, B i j * (P i l - P j l) * (Real.log (P i l) - Real.log (P j l)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [hBsym j i]
    ring
  have hid : -(∑ i, ∑ l, μ i * D i l * (Real.log (P i l / μ l) + 1))
      = (1 / 2) * ∑ i, ∑ j, ∑ l,
          B i j * (P i l - P j l) * (Real.log (P i l) - Real.log (P j l)) := by
    rw [hA]
    linarith [hswap, hcomb]
  refine ⟨hid, ?_⟩
  have hle : ∑ i, ∑ j, ∑ l, B i j * (4 * (Real.sqrt (P i l) - Real.sqrt (P j l)) ^ 2)
      ≤ ∑ i, ∑ j, ∑ l, B i j * (P i l - P j l) * (Real.log (P i l) - Real.log (P j l)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro l _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (four_sqrt_sq_le (hP i l) (hP j l)) (hBnn i j)
  have e : ∑ i, ∑ j, ∑ l, B i j * (4 * (Real.sqrt (P i l) - Real.sqrt (P j l)) ^ 2)
      = 4 * ∑ i, ∑ j, ∑ l, B i j * (Real.sqrt (P i l) - Real.sqrt (P j l)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hid]
  linarith [hle, e]

end LewisDissipation

#print axioms LewisDissipation.four_sqrt_sq_le
#print axioms LewisDissipation.entropy_dissipation
