import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace HodgePositiveSolve

open Filter Topology

/-- Positive rational perturbation lemma (Cramer's rule): a 2×2 affine system over ℚ whose
coefficients are continuous at `0`, with nonzero determinant at `0` and a strictly positive
solution at `0`, has a strictly positive solution for all rational `t` near `0`. -/
theorem positive_perturbation (a b c d u v : ℚ → ℚ)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (hc : ContinuousAt c 0)
    (hd : ContinuousAt d 0) (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (hdet : a 0 * d 0 - b 0 * c 0 ≠ 0) (x0 y0 : ℚ) (hx0 : 0 < x0) (hy0 : 0 < y0)
    (heq1 : a 0 * x0 + b 0 * y0 = u 0) (heq2 : c 0 * x0 + d 0 * y0 = v 0) :
    ∀ᶠ t in 𝓝 (0:ℚ), ∃ x y : ℚ, 0 < x ∧ 0 < y ∧
      a t * x + b t * y = u t ∧ c t * x + d t * y = v t := by
  have hDc : ContinuousAt (fun t => a t * d t - b t * c t) 0 := (ha.mul hd).sub (hb.mul hc)
  have hXc : ContinuousAt
      (fun t => (u t * d t - b t * v t) / (a t * d t - b t * c t)) 0 :=
    ((hu.mul hd).sub (hb.mul hv)).div hDc hdet
  have hYc : ContinuousAt
      (fun t => (a t * v t - u t * c t) / (a t * d t - b t * c t)) 0 :=
    ((ha.mul hv).sub (hu.mul hc)).div hDc hdet
  have hX0 : (u 0 * d 0 - b 0 * v 0) / (a 0 * d 0 - b 0 * c 0) = x0 := by
    rw [div_eq_iff hdet, ← heq1, ← heq2]; ring
  have hY0 : (a 0 * v 0 - u 0 * c 0) / (a 0 * d 0 - b 0 * c 0) = y0 := by
    rw [div_eq_iff hdet, ← heq1, ← heq2]; ring
  have hX : ∀ᶠ t in 𝓝 (0:ℚ), 0 < (u t * d t - b t * v t) / (a t * d t - b t * c t) :=
    hXc.eventually (lt_mem_nhds (by
      show 0 < (u 0 * d 0 - b 0 * v 0) / (a 0 * d 0 - b 0 * c 0)
      rw [hX0]; exact hx0))
  have hY : ∀ᶠ t in 𝓝 (0:ℚ), 0 < (a t * v t - u t * c t) / (a t * d t - b t * c t) :=
    hYc.eventually (lt_mem_nhds (by
      show 0 < (a 0 * v 0 - u 0 * c 0) / (a 0 * d 0 - b 0 * c 0)
      rw [hY0]; exact hy0))
  have hD : ∀ᶠ t in 𝓝 (0:ℚ), a t * d t - b t * c t ≠ 0 := hDc.eventually_ne hdet
  filter_upwards [hX, hY, hD] with t hXt hYt hDt
  refine ⟨(u t * d t - b t * v t) / (a t * d t - b t * c t),
    (a t * v t - u t * c t) / (a t * d t - b t * c t), hXt, hYt, ?_, ?_⟩
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hDt]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hDt]; ring

/-- Any property holding eventually near `0` in ℚ holds at some positive `1/(p*n+1)`. -/
theorem exists_inv_form {P : ℚ → Prop} (hP : ∀ᶠ t in 𝓝 (0:ℚ), P t) (p : ℕ) (hp : 0 < p) :
    ∃ n : ℕ, 0 < (1:ℚ) / (p * n + 1) ∧ P (1 / (p * n + 1)) := by
  have hP' : {t | P t} ∈ 𝓝 (0:ℚ) := hP
  obtain ⟨l, w, ⟨hl, hw⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hP'
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / w)
  have hpn : (0:ℚ) ≤ (p:ℚ) * n := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpos : (0:ℚ) < p * n + 1 := by linarith
  have hp1 : (1:ℚ) ≤ p := by exact_mod_cast hp
  have hnw : 1 < (n:ℚ) * w := (div_lt_iff₀ hw).mp hn
  have hq : 0 < (1:ℚ) / (p * n + 1) := div_pos one_pos hpos
  refine ⟨n, hq, hsub ⟨by linarith, ?_⟩⟩
  rw [div_lt_iff₀ hpos]
  nlinarith [mul_nonneg (mul_nonneg hw.le (Nat.cast_nonneg n : (0:ℚ) ≤ n)) (sub_nonneg.2 hp1)]

/-- Combined statement: a strictly positive solution exists at a positive parameter
`t = 1/(p*n+1)`, for any fixed natural `p > 0`. -/
theorem exists_positive_param_solution (a b c d u v : ℚ → ℚ)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (hc : ContinuousAt c 0)
    (hd : ContinuousAt d 0) (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (hdet : a 0 * d 0 - b 0 * c 0 ≠ 0) (x0 y0 : ℚ) (hx0 : 0 < x0) (hy0 : 0 < y0)
    (heq1 : a 0 * x0 + b 0 * y0 = u 0) (heq2 : c 0 * x0 + d 0 * y0 = v 0)
    (p : ℕ) (hp : 0 < p) :
    ∃ n : ℕ, 0 < (1:ℚ) / (p * n + 1) ∧ ∃ x y : ℚ, 0 < x ∧ 0 < y ∧
      a (1 / (p * n + 1)) * x + b (1 / (p * n + 1)) * y = u (1 / (p * n + 1)) ∧
      c (1 / (p * n + 1)) * x + d (1 / (p * n + 1)) * y = v (1 / (p * n + 1)) :=
  exists_inv_form (positive_perturbation a b c d u v ha hb hc hd hu hv hdet x0 y0 hx0 hy0
    heq1 heq2) p hp

/-- Multiplication in the abstract quadratic field ℚ(w), w² = -c, elements as pairs
`(r, s) ↦ r + s w`. -/
def qmul (c : ℚ) (p q : ℚ × ℚ) : ℚ × ℚ :=
  (p.1 * q.1 - c * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Determinant of two elements of ℚ(w) as coordinate columns over ℚ. -/
def qdet (p q : ℚ × ℚ) : ℚ := p.1 * q.2 - p.2 * q.1

/-- The columns (D − E w)(x + y' w) and (D + E w)(x + y' w), w = sqrt(−c), have nonzero
determinant for D, E, c > 0 and (x, y') ≠ 0; hence they form a ℚ-basis of ℚ(w). -/
theorem columns_det_ne_zero (D E c x y : ℚ) (hD : 0 < D) (hE : 0 < E) (hc : 0 < c)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    qdet (qmul c (D, -E) (x, y)) (qmul c (D, E) (x, y)) ≠ 0 := by
  have key : qdet (qmul c (D, -E) (x, y)) (qmul c (D, E) (x, y))
      = 2 * D * E * (x * x + c * (y * y)) := by
    simp only [qdet, qmul]; ring
  have hs : 0 < x * x + c * (y * y) := by
    rcases hxy with hx | hy
    · have h1 := mul_self_pos.2 hx
      have h2 := mul_nonneg hc.le (mul_self_nonneg y)
      linarith
    · have h1 := mul_self_nonneg x
      have h2 := mul_pos hc (mul_self_pos.2 hy)
      linarith
  rw [key]
  have := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℚ) < 2) hD) hE) hs
  exact ne_of_gt this

end HodgePositiveSolve

#print axioms HodgePositiveSolve.positive_perturbation
#print axioms HodgePositiveSolve.exists_inv_form
#print axioms HodgePositiveSolve.exists_positive_param_solution
#print axioms HodgePositiveSolve.columns_det_ne_zero
