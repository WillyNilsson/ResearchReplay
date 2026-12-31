import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FivePairStrict

Endpoint pair estimates (Lemma `end` of FivePoint.tex).

Notation: `c = c_i`, `d = c_j`, `x = x_i`, `y = x_j`, `s = s_i`, `t = s_j`, `p = h_i`,
`q = h_j`. These are nonnegative roots: `s² = c² - 1`, `t² = d² - 1`, `p² = 1 - x²`,
`q² = 1 - y²`. With `x ≥ y` we take `A = (1+x)(1-y)` and `B = (1-x)(1+y)`.
Then `A + B = 2(1 - xy)` and `AB = p²q²`. Since `K = st / ((c-1)(d-1))`, the condition
`A ≤ K² B` in cross-multiplied form reads `(c-1)(d-1)A ≤ (c+1)(d+1)B`.

`F_{ij}²` is the expression `Fsq` below. It is the expression forced by the identity in the
manuscript, which is verified here by `ring`. `F_{ij}` is its nonnegative square root.
-/

namespace FivePairStrict

/-- The square `F_{ij}²`. -/
noncomputable def Fsq (c d x y s t p q : ℝ) : ℝ :=
  (c^2 - 1) + (d^2 - 1) + x^2 + y^2 + 2*c*d*x*y + 2*(s*t*p*q)

/-- `F_{ij}` as the nonnegative square root. -/
noncomputable def F (c d x y s t p q : ℝ) : ℝ := Real.sqrt (Fsq c d x y s t p q)

lemma nonneg_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : (0:ℝ) < a + b)]

lemma prod_sq {c d x y s t p q : ℝ}
    (hs : s^2 = c^2 - 1) (ht : t^2 = d^2 - 1) (hp : p^2 = 1 - x^2) (hq : q^2 = 1 - y^2) :
    (s*t*p*q)^2 = ((c-1)*(d-1)*((1+x)*(1-y))) * ((c+1)*(d+1)*((1-x)*(1+y))) := by
  have h : (s*t*p*q)^2 = s^2*t^2*p^2*q^2 := by ring
  rw [h, hs, ht, hp, hq]
  ring

lemma lt_sqrt_of (r E : ℝ) (h : r^2 < E) : r < Real.sqrt E := by
  have hE : 0 ≤ E := le_trans (sq_nonneg r) h.le
  have h2 := Real.sq_sqrt hE
  have h0 := Real.sqrt_nonneg E
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul hc hc h0 (le_trans h0 hc)]

/-- The derived lower bound `s t p q ≥ (c-1)(d-1)(1-xy)`. It is not assumed. -/
theorem stpq_lower {c d x y s t p q : ℝ} (hc : 1 < c) (hd : 1 < d)
    (hs : s^2 = c^2 - 1) (ht : t^2 = d^2 - 1) (hp : p^2 = 1 - x^2) (hq : q^2 = 1 - y^2)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hx0 : -1 < x) (hx1 : x < 1) (hy0 : -1 < y) (hy1 : y < 1) (hxy : y ≤ x)
    (hbd : (c-1)*(d-1)*((1+x)*(1-y)) ≤ (c+1)*(d+1)*((1-x)*(1+y))) :
    (c-1)*(d-1)*(1 - x*y) ≤ s*t*p*q := by
  have ha0 : 0 ≤ (c-1)*(d-1)*((1+x)*(1-y)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hb0 : 0 ≤ s*t*p*q := mul_nonneg (mul_nonneg (mul_nonneg hs0 ht0) hp0) hq0
  have hsq : ((c-1)*(d-1)*((1+x)*(1-y)))^2 ≤ (s*t*p*q)^2 := by
    rw [prod_sq hs ht hp hq, sq]
    exact mul_le_mul_of_nonneg_left hbd ha0
  have h1 := nonneg_le_of_sq_le hb0 hsq
  have hn : 0 ≤ (c-1)*(d-1)*(x-y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have key : (c-1)*(d-1)*((1+x)*(1-y)) - (c-1)*(d-1)*(1 - x*y) = (c-1)*(d-1)*(x-y) := by
    ring
  linarith

/-- Scope: strict inequality `F > c+d-2+(x+y)` for an interior pair with `A ≤ K² B`. -/
theorem F_gt_plus {c d x y s t p q : ℝ} (hc : 1 < c) (hd : 1 < d)
    (hs : s^2 = c^2 - 1) (ht : t^2 = d^2 - 1) (hp : p^2 = 1 - x^2) (hq : q^2 = 1 - y^2)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hx0 : -1 < x) (hx1 : x < 1) (hy0 : -1 < y) (hy1 : y < 1) (hxy : y ≤ x)
    (hbd : (c-1)*(d-1)*((1+x)*(1-y)) ≤ (c+1)*(d+1)*((1-x)*(1+y))) :
    c + d - 2 + (x + y) < F c d x y s t p q := by
  have key := stpq_lower hc hd hs ht hp hq hs0 ht0 hp0 hq0 hx0 hx1 hy0 hy1 hxy hbd
  have hid : Fsq c d x y s t p q - (c + d - 2 + (x + y))^2
      = 2*((c+d-2)*(1-x)*(1-y) + s*t*p*q - (c-1)*(d-1)*(1 - x*y)) := by
    unfold Fsq; ring
  have hpos : 0 < (c+d-2)*(1-x)*(1-y) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  unfold F
  apply lt_sqrt_of
  linarith

/-- Scope: strict inequality `F > c+d-2-(x+y)` (the other sign) under the same hypotheses. -/
theorem F_gt_minus {c d x y s t p q : ℝ} (hc : 1 < c) (hd : 1 < d)
    (hs : s^2 = c^2 - 1) (ht : t^2 = d^2 - 1) (hp : p^2 = 1 - x^2) (hq : q^2 = 1 - y^2)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hx0 : -1 < x) (hx1 : x < 1) (hy0 : -1 < y) (hy1 : y < 1) (hxy : y ≤ x)
    (hbd : (c-1)*(d-1)*((1+x)*(1-y)) ≤ (c+1)*(d+1)*((1-x)*(1+y))) :
    c + d - 2 - (x + y) < F c d x y s t p q := by
  have key := stpq_lower hc hd hs ht hp hq hs0 ht0 hp0 hq0 hx0 hx1 hy0 hy1 hxy hbd
  have hid : Fsq c d x y s t p q - (c + d - 2 - (x + y))^2
      = 2*((c+d-2)*(1+x)*(1+y) + s*t*p*q - (c-1)*(d-1)*(1 - x*y)) := by
    unfold Fsq; ring
  have hpos : 0 < (c+d-2)*(1+x)*(1+y) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  unfold F
  apply lt_sqrt_of
  linarith

/-- The square-difference identity
`(c+d-x+y)² - F² = (√((c+1)(d+1)B) - √((c-1)(d-1)A))²`. -/
theorem boundary_identity {c d x y s t p q : ℝ} (hc : 1 < c) (hd : 1 < d)
    (hs : s^2 = c^2 - 1) (ht : t^2 = d^2 - 1) (hp : p^2 = 1 - x^2) (hq : q^2 = 1 - y^2)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hx0 : -1 < x) (hx1 : x < 1) (hy0 : -1 < y) (hy1 : y < 1) :
    (c + d - x + y)^2 - Fsq c d x y s t p q
      = (Real.sqrt ((c+1)*(d+1)*((1-x)*(1+y)))
          - Real.sqrt ((c-1)*(d-1)*((1+x)*(1-y))))^2 := by
  have ha0 : 0 ≤ (c-1)*(d-1)*((1+x)*(1-y)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hM0 : 0 ≤ (c+1)*(d+1)*((1-x)*(1+y)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hb0 : 0 ≤ s*t*p*q := mul_nonneg (mul_nonneg (mul_nonneg hs0 ht0) hp0) hq0
  have hMa : (c+1)*(d+1)*((1-x)*(1+y)) * ((c-1)*(d-1)*((1+x)*(1-y))) = (s*t*p*q)^2 := by
    rw [prod_sq hs ht hp hq]; ring
  have hprod : Real.sqrt ((c+1)*(d+1)*((1-x)*(1+y)))
      * Real.sqrt ((c-1)*(d-1)*((1+x)*(1-y))) = s*t*p*q := by
    rw [← Real.sqrt_mul hM0, hMa]
    exact Real.sqrt_sq hb0
  have e1 := Real.sq_sqrt hM0
  have e2 := Real.sq_sqrt ha0
  have hid : (c + d - x + y)^2 - Fsq c d x y s t p q
      = (c+1)*(d+1)*((1-x)*(1+y)) + (c-1)*(d-1)*((1+x)*(1-y)) - 2*(s*t*p*q) := by
    unfold Fsq; ring
  have hexp : (Real.sqrt ((c+1)*(d+1)*((1-x)*(1+y)))
          - Real.sqrt ((c-1)*(d-1)*((1+x)*(1-y))))^2
      = Real.sqrt ((c+1)*(d+1)*((1-x)*(1+y)))^2
        + Real.sqrt ((c-1)*(d-1)*((1+x)*(1-y)))^2
        - 2*(Real.sqrt ((c+1)*(d+1)*((1-x)*(1+y)))
          * Real.sqrt ((c-1)*(d-1)*((1+x)*(1-y)))) := by ring
  linarith

/-- Scope: at the boundary `A = K² B` (cross-multiplied form), `F = c + d - x + y` exactly. -/
theorem F_boundary {c d x y s t p q : ℝ} (hc : 1 < c) (hd : 1 < d)
    (hs : s^2 = c^2 - 1) (ht : t^2 = d^2 - 1) (hp : p^2 = 1 - x^2) (hq : q^2 = 1 - y^2)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hx0 : -1 < x) (hx1 : x < 1) (hy0 : -1 < y) (hy1 : y < 1)
    (hb : (c-1)*(d-1)*((1+x)*(1-y)) = (c+1)*(d+1)*((1-x)*(1+y))) :
    F c d x y s t p q = c + d - x + y := by
  have ha0 : 0 ≤ (c-1)*(d-1)*((1+x)*(1-y)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hb0 : 0 ≤ s*t*p*q := mul_nonneg (mul_nonneg (mul_nonneg hs0 ht0) hp0) hq0
  have hsq : (s*t*p*q)^2 = ((c-1)*(d-1)*((1+x)*(1-y)))^2 := by
    rw [prod_sq hs ht hp hq, ← hb]; ring
  have heq : s*t*p*q = (c-1)*(d-1)*((1+x)*(1-y)) :=
    le_antisymm (nonneg_le_of_sq_le ha0 hsq.le) (nonneg_le_of_sq_le hb0 hsq.ge)
  have hid : (c + d - x + y)^2 - Fsq c d x y s t p q
      = (c+1)*(d+1)*((1-x)*(1+y)) + (c-1)*(d-1)*((1+x)*(1-y)) - 2*(s*t*p*q) := by
    unfold Fsq; ring
  have hE : Fsq c d x y s t p q = (c + d - x + y)^2 := by linarith
  unfold F
  rw [hE]
  exact Real.sqrt_sq (by linarith)

end FivePairStrict

-- Scope: derived bound s t p q ≥ (c-1)(d-1)(1-xy)
#print axioms FivePairStrict.stpq_lower
-- Scope: strict inequality, plus sign
#print axioms FivePairStrict.F_gt_plus
-- Scope: strict inequality, minus sign
#print axioms FivePairStrict.F_gt_minus
-- Scope: square-difference identity
#print axioms FivePairStrict.boundary_identity
-- Scope: boundary equality F = c+d-x+y
#print axioms FivePairStrict.F_boundary
