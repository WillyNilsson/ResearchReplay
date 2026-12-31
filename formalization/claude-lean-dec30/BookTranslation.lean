import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moving-spine interpolation step, in coordinates

Coordinates: the spine is a line. A point is recorded by its horizontal
coordinate along the spine and its height (distance to the spine).

Background modelling hypothesis (outside the scope of this file, encoded as a
definition): two half-planes glued along their common spine form a plane.
So the book distance between points on *different* pages, at heights
`a, b ≥ 0` and horizontal offset `h`, has square `h^2 + (a+b)^2`. This is
`bookSq h a b`.

How the supporting line enters (stated as explicit hypotheses):
* `X, Y` lie on the side of the supporting spine opposite to the common
  marks, at heights `x, y > 0` and horizontal offset `h`.
* Their planar (same-plane) distance is `|X-Y| = sqrt(h^2+(x-y)^2)`.
  The manuscript's `d(x,y) > |X-Y|` gives `hlo : h^2+(x-y)^2 ≤ d^2`.
* Their unfolded distance is `|X-P|+|P-Y| = sqrt(h^2+(x+y)^2)`.
  The CAT comparison `d(x,y) ≤ |X-P|+|P-Y|` gives
  `hhi : d^2 ≤ h^2+(x+y)^2`.
* Translating the spine towards `X, Y` by `t` changes the heights of `X, Y`
  to `x-t, y-t`. A common mark of signed height `r ≤ 0` (opposite side) then
  has height `t-r` on its own page.

The continuity / intermediate-value argument of the manuscript is replaced
by an explicit closed form for the shift.
-/

namespace BookTranslation

/-- Squared book distance between points on different pages at heights `a`, `b`
with horizontal offset `h` (unfolding the two pages into a plane). -/
def bookSq (h a b : ℝ) : ℝ := h ^ 2 + (a + b) ^ 2

/-- Closed form of the spine shift. -/
noncomputable def shift (x y h d : ℝ) : ℝ := (x + y - Real.sqrt (d ^ 2 - h ^ 2)) / 2

theorem shift_spec (x y h d : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hlo : h ^ 2 + (x - y) ^ 2 ≤ d ^ 2) (hhi : d ^ 2 ≤ h ^ 2 + (x + y) ^ 2) :
    0 ≤ shift x y h d ∧ shift x y h d ≤ min x y ∧
      d ^ 2 = bookSq h (x - shift x y h d) (y - shift x y h d) := by
  have hnn : 0 ≤ d ^ 2 - h ^ 2 := by linarith [sq_nonneg (x - y)]
  have hs2 : Real.sqrt (d ^ 2 - h ^ 2) ^ 2 = d ^ 2 - h ^ 2 := Real.sq_sqrt hnn
  have hup : Real.sqrt (d ^ 2 - h ^ 2) ≤ x + y := by
    have h1 : Real.sqrt (d ^ 2 - h ^ 2) ≤ Real.sqrt ((x + y) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq (by linarith)] at h1
    exact h1
  have hlow : |x - y| ≤ Real.sqrt (d ^ 2 - h ^ 2) := by
    have h1 : Real.sqrt ((x - y) ^ 2) ≤ Real.sqrt (d ^ 2 - h ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq_eq_abs] at h1
    exact h1
  have hab := abs_le.mp hlow
  unfold shift
  refine ⟨by linarith, le_min (by linarith [hab.1]) (by linarith [hab.2]), ?_⟩
  unfold bookSq
  linear_combination (-1 : ℝ) * hs2

theorem shift_unique (x y h d t : ℝ) (htx : t ≤ x) (hty : t ≤ y)
    (heq : d ^ 2 = bookSq h (x - t) (y - t)) : t = shift x y h d := by
  have hu : 0 ≤ x + y - 2 * t := by linarith
  unfold bookSq at heq
  have h1 : d ^ 2 - h ^ 2 = (x + y - 2 * t) ^ 2 := by linear_combination heq
  unfold shift
  rw [h1, Real.sqrt_sq hu]
  ring

/-- Signed-side distances to an opposite mark of height `r ≤ 0` are invariant
under translating the spine by `t ∈ [0, x]`, and the sides are preserved. -/
theorem mark_invariant (x r p t : ℝ) (hr : r ≤ 0) (ht0 : 0 ≤ t) (htx : t ≤ x) :
    0 ≤ x - t ∧ 0 ≤ t - r ∧ bookSq p (x - t) (t - r) = bookSq p x (-r) := by
  refine ⟨by linarith, by linarith, ?_⟩
  unfold bookSq
  ring

/- Scope: the full moving-spine interpolation step in coordinates.
Under the two supporting-line inequalities, given in squared form, the
following hold. There is a unique shift `t ∈ [0, min x y]` with
`d^2 = h^2 + (x+y-2t)^2`, and it equals `(x+y-sqrt(d^2-h^2))/2`. For this
shift, all distances from `X` and `Y` to opposite marks of height `r ≤ 0`
are unchanged, and the sides are preserved. -/
theorem moving_spine (x y h d : ℝ) (hx : 0 < x) (hy : 0 < y) (_hd : 0 ≤ d)
    (hlo : h ^ 2 + (x - y) ^ 2 ≤ d ^ 2) (hhi : d ^ 2 ≤ h ^ 2 + (x + y) ^ 2) :
    (∃! t : ℝ, 0 ≤ t ∧ t ≤ min x y ∧ d ^ 2 = bookSq h (x - t) (y - t)) ∧
    (0 ≤ shift x y h d ∧ shift x y h d ≤ min x y ∧
      d ^ 2 = h ^ 2 + (x + y - 2 * shift x y h d) ^ 2) ∧
    (∀ r p : ℝ, r ≤ 0 →
      (0 ≤ x - shift x y h d ∧ 0 ≤ shift x y h d - r ∧
        bookSq p (x - shift x y h d) (shift x y h d - r) = bookSq p x (-r)) ∧
      (0 ≤ y - shift x y h d ∧ 0 ≤ shift x y h d - r ∧
        bookSq p (y - shift x y h d) (shift x y h d - r) = bookSq p y (-r))) := by
  obtain ⟨h0, hmin, heq⟩ := shift_spec x y h d hx hy hlo hhi
  have hsx : shift x y h d ≤ x := (le_min_iff.mp hmin).1
  have hsy : shift x y h d ≤ y := (le_min_iff.mp hmin).2
  refine ⟨⟨shift x y h d, ⟨h0, hmin, heq⟩, ?_⟩, ⟨h0, hmin, ?_⟩, ?_⟩
  · intro t ht
    exact shift_unique x y h d t (le_min_iff.mp ht.2.1).1 (le_min_iff.mp ht.2.1).2 ht.2.2
  · rw [heq]
    unfold bookSq
    ring
  · intro r p hr
    exact ⟨mark_invariant x r p _ hr h0 hsx, mark_invariant y r p _ hr h0 hsy⟩

end BookTranslation

#print axioms BookTranslation.moving_spine
