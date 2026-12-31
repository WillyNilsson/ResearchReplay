import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FiveBoundary

Boundary-crossing feasibility for one pair (Lemma `line` of FivePoint.tex).

Notation: `c = c_i`, `d = c_j`, `x = x_i`, `y = x_j`, with `c, d > 1` and
`-1 ≤ y ≤ x ≤ 1`. The paper's condition `A ≥ K^2 B` is cleared of
denominators as
`(x+1)(1-y)(c-1)(d-1) ≥ (1-x)(1+y)(c+1)(d+1)`.

The interval endpoints are `hi = (cx-1)/(c-x)` and `lo = (1+dy)/(d+y)`.
Here `c - x > 0` and `d + y > 0` always hold, including at the endpoints
`x = 1` and `y = -1`. So no division by zero occurs.

The relation `(seg)` of the paper is outside this excerpt. It is taken in
its expanded form as an explicit hypothesis `hsegi` / `hsegj`.
-/

namespace FiveBoundary

/-- First constraint as an upper endpoint: `c(x-t) ≥ 1-tx ↔ t ≤ (cx-1)/(c-x)`. -/
theorem cond_i_iff {c x t : ℝ} (hc : 1 < c) (hx : x ≤ 1) :
    c * (x - t) ≥ 1 - t * x ↔ t ≤ (c * x - 1) / (c - x) := by
  have hpos : 0 < c - x := by linarith
  rw [le_div_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- Second constraint as a lower endpoint: `d(t-y) ≥ 1-ty ↔ (1+dy)/(d+y) ≤ t`. -/
theorem cond_j_iff {d y t : ℝ} (hd : 1 < d) (hy : -1 ≤ y) :
    d * (t - y) ≥ 1 - t * y ↔ (1 + d * y) / (d + y) ≤ t := by
  have hpos : 0 < d + y := by linarith
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- The upper endpoint lies below `x`. -/
theorem hi_le_x {c x : ℝ} (hc : 1 < c) (hx0 : -1 ≤ x) (hx : x ≤ 1) :
    (c * x - 1) / (c - x) ≤ x := by
  have hpos : 0 < c - x := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

/-- The lower endpoint lies above `y`. -/
theorem y_le_lo {d y : ℝ} (hd : 1 < d) (hy : -1 ≤ y) (hy1 : y ≤ 1) :
    y ≤ (1 + d * y) / (d + y) := by
  have hpos : 0 < d + y := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith

-- Scope: the exact feasibility equivalence for boundary crossing.
-- It holds for all real `c, d > 1` and `-1 ≤ y ≤ x ≤ 1`, endpoints included.
theorem feasibility_iff {c d x y : ℝ} (hc : 1 < c) (hd : 1 < d)
    (hy1 : -1 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    (x + 1) * (1 - y) * (c - 1) * (d - 1) ≥ (1 - x) * (1 + y) * (c + 1) * (d + 1) ↔
      ∃ t : ℝ, y ≤ t ∧ t ≤ x ∧ c * (x - t) ≥ 1 - t * x ∧ d * (t - y) ≥ 1 - t * y := by
  have hcx : 0 < c - x := by linarith
  have hdy : 0 < d + y := by linarith
  constructor
  · intro hB
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (c - x) = c * x - 1 :=
      ⟨(c * x - 1) / (c - x), div_mul_cancel₀ _ (ne_of_gt hcx)⟩
    have e : (t * (d + y)) * (c - x) = (c * x - 1) * (d + y) := by
      rw [← ht]; ring
    have hj : 1 + d * y ≤ t * (d + y) := by
      by_contra h
      push_neg at h
      nlinarith [mul_lt_mul_of_pos_right h hcx, e, hB]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · by_contra h
      push_neg at h
      nlinarith [mul_pos (sub_pos.2 h) hdy]
    · by_contra h
      push_neg at h
      nlinarith [mul_pos (sub_pos.2 h) hcx]
    · nlinarith [ht]
    · nlinarith [hj]
  · rintro ⟨t, _, _, h1, h2⟩
    have a : 0 ≤ (t * (d + y) - (1 + d * y)) * (c - x) :=
      mul_nonneg (by nlinarith) hcx.le
    have b : 0 ≤ ((c * x - 1) - t * (c - x)) * (d + y) :=
      mul_nonneg (by nlinarith) hdy.le
    nlinarith [a, b]

-- Scope: the same condition stated with the two interval endpoints.
theorem feasibility_iff_endpoints {c d x y : ℝ} (hc : 1 < c) (hd : 1 < d)
    (hy1 : -1 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    (x + 1) * (1 - y) * (c - 1) * (d - 1) ≥ (1 - x) * (1 + y) * (c + 1) * (d + 1) ↔
      (1 + d * y) / (d + y) ≤ (c * x - 1) / (c - x) := by
  rw [feasibility_iff hc hd hy1 hyx hx1]
  constructor
  · rintro ⟨t, _, _, h1, h2⟩
    exact le_trans ((cond_j_iff hd hy1).1 h2) ((cond_i_iff hc hx1).1 h1)
  · intro h
    refine ⟨(c * x - 1) / (c - x),
      le_trans (y_le_lo hd hy1 (le_trans hyx hx1)) h,
      hi_le_x hc (le_trans hy1 hyx) hx1,
      (cond_i_iff hc hx1).2 le_rfl, (cond_j_iff hd hy1).2 h⟩

/-- Squared expansion: if `e ≤ c a` with `c ≥ 1` and `r ≥ 1`, then
`a² + 2(r-1)e + (r-1)² ≤ (a + c(r-1))²`. -/
theorem sq_expansion_bound {c r a e : ℝ} (hc : 1 ≤ c) (hr : 1 ≤ r) (h : e ≤ c * a) :
    a ^ 2 + 2 * (r - 1) * e + (r - 1) ^ 2 ≤ (a + c * (r - 1)) ^ 2 := by
  have h1 : 0 ≤ (r - 1) * (c * a - e) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (c ^ 2 - 1) * (r - 1) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  nlinarith [h1, h2]

/-- Comparing nonnegative quantities through their squares. -/
theorem le_of_sq_le_sq_nonneg {D S : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) (h : D ^ 2 ≤ S ^ 2) :
    D ≤ S := by
  by_contra hlt
  push_neg at hlt
  nlinarith

-- Scope: the one-edge bound.
-- Assume the boundary condition and the expanded form of (seg) as hypotheses.
-- Then for some `t` in `[y,x]` the two distance bounds and the triangle
-- inequality give
-- `d(u_i,u_j) ≤ (x - y) + c(r_i - 1) + d(r_j - 1)`.
theorem one_edge {X : Type*} [MetricSpace X] (ui uj : X) (p : ℝ → X)
    {c d x y ri rj : ℝ} (hc : 1 < c) (hd : 1 < d)
    (hy1 : -1 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) (hri : 1 ≤ ri) (hrj : 1 ≤ rj)
    (hsegi : ∀ t, y ≤ t → t ≤ x →
      dist ui (p t) ^ 2 ≤ (x - t) ^ 2 + 2 * (ri - 1) * (1 - t * x) + (ri - 1) ^ 2)
    (hsegj : ∀ t, y ≤ t → t ≤ x →
      dist uj (p t) ^ 2 ≤ (y - t) ^ 2 + 2 * (rj - 1) * (1 - t * y) + (rj - 1) ^ 2)
    (hB : (x + 1) * (1 - y) * (c - 1) * (d - 1) ≥ (1 - x) * (1 + y) * (c + 1) * (d + 1)) :
    dist ui uj ≤ (x - y) + c * (ri - 1) + d * (rj - 1) := by
  obtain ⟨t, hyt, htx, h1, h2⟩ := (feasibility_iff hc hd hy1 hyx hx1).1 hB
  have di : dist ui (p t) ≤ (x - t) + c * (ri - 1) := by
    apply le_of_sq_le_sq_nonneg dist_nonneg
    · nlinarith
    · have hb := sq_expansion_bound (a := x - t) (e := 1 - t * x) hc.le hri (by linarith)
      linarith [hsegi t hyt htx]
  have dj : dist uj (p t) ≤ (t - y) + d * (rj - 1) := by
    apply le_of_sq_le_sq_nonneg dist_nonneg
    · nlinarith
    · have hb := sq_expansion_bound (a := t - y) (e := 1 - t * y) hd.le hrj (by linarith)
      have hsq : (y - t) ^ 2 = (t - y) ^ 2 := by ring
      have := hsegj t hyt htx
      rw [hsq] at this
      linarith
  linarith [dist_triangle ui (p t) uj, dist_comm (p t) uj]

-- Scope: the one-edge bound in the paper's form `L_ij ≥ c_i + c_j - x_i + x_j`.
-- Here `L_ij` is read as `c_i r_i + c_j r_j - d(u_i,u_j)`.
-- This reading is an interpretation, because the definition of `L_ij` is not
-- in the excerpt.
theorem one_edge_L {X : Type*} [MetricSpace X] (ui uj : X) (p : ℝ → X)
    {c d x y ri rj : ℝ} (hc : 1 < c) (hd : 1 < d)
    (hy1 : -1 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) (hri : 1 ≤ ri) (hrj : 1 ≤ rj)
    (hsegi : ∀ t, y ≤ t → t ≤ x →
      dist ui (p t) ^ 2 ≤ (x - t) ^ 2 + 2 * (ri - 1) * (1 - t * x) + (ri - 1) ^ 2)
    (hsegj : ∀ t, y ≤ t → t ≤ x →
      dist uj (p t) ^ 2 ≤ (y - t) ^ 2 + 2 * (rj - 1) * (1 - t * y) + (rj - 1) ^ 2)
    (hB : (x + 1) * (1 - y) * (c - 1) * (d - 1) ≥ (1 - x) * (1 + y) * (c + 1) * (d + 1)) :
    c * ri + d * rj - dist ui uj ≥ c + d - x + y := by
  have := one_edge ui uj p hc hd hy1 hyx hx1 hri hrj hsegi hsegj hB
  linarith

end FiveBoundary

#print axioms FiveBoundary.feasibility_iff
#print axioms FiveBoundary.feasibility_iff_endpoints
#print axioms FiveBoundary.one_edge
#print axioms FiveBoundary.one_edge_L
