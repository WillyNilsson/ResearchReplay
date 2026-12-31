import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CrossBarycenter

This file formalizes two inequalities from the source:

* the variance inequality `(eq:var)` for a minimizer of a finite weighted sum of
  squared distances, and
* the two-barycenter bound `(eq:lip)`.

The space is an arbitrary type `X` with a real-valued function `d : X → X → ℝ`.
The CAT(0) / (CN) interpolation inequality is assumed for every pair of points
and every `0 < t < 1`. No differentiability, completeness or metric axioms are
used. Symmetry of `d` is used only in the two-barycenter bound.

Existence of the minimizer (proved in the source via completeness) is **not**
proved here. It is taken as an explicit hypothesis, namely minimality of `b`.
-/

namespace CrossBarycenter

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι]

/-- Weighted energy `E_w(y) = ∑ i, w i * d(y, z i)^2`. -/
def E (d : X → X → ℝ) (z : ι → X) (w : ι → ℝ) (y : X) : ℝ :=
  ∑ i, w i * d y (z i) ^ 2

/-- The (CN) interpolation inequality: along every segment from `x` to `y` and for
every `0 < t < 1` there is a point `m` satisfying, for all `p`,
`d(m,p)^2 ≤ (1-t) d(x,p)^2 + t d(y,p)^2 - t(1-t) d(x,y)^2`. -/
def CN (d : X → X → ℝ) : Prop :=
  ∀ x y : X, ∀ t : ℝ, 0 < t → t < 1 → ∃ m : X, ∀ p : X,
    d m p ^ 2 ≤ (1 - t) * d x p ^ 2 + t * d y p ^ 2 - t * (1 - t) * d x y ^ 2

/-- Summed form of (CN) for a probability vector `w`. -/
lemma interp_sum (d : X → X → ℝ) (z : ι → X) (w : ι → ℝ) (hCN : CN d)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (b y : X) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ m : X, E d z w m ≤
      (1 - t) * E d z w b + t * E d z w y - t * (1 - t) * d b y ^ 2 := by
  obtain ⟨m, hm⟩ := hCN b y t ht0 ht1
  refine ⟨m, ?_⟩
  unfold E
  calc ∑ i, w i * d m (z i) ^ 2
      ≤ ∑ i, w i * ((1 - t) * d b (z i) ^ 2 + t * d y (z i) ^ 2
          - t * (1 - t) * d b y ^ 2) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hm (z i)) (hw i))
    _ = (1 - t) * ∑ i, w i * d b (z i) ^ 2 + t * ∑ i, w i * d y (z i) ^ 2
          - t * (1 - t) * d b y ^ 2 * ∑ i, w i := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = (1 - t) * ∑ i, w i * d b (z i) ^ 2 + t * ∑ i, w i * d y (z i) ^ 2
          - t * (1 - t) * d b y ^ 2 := by
        rw [hsum, mul_one]

/- Scope: variance inequality (eq:var). If `b` minimizes `E_w` for a probability
vector `w` under (CN), then `E_w(b) + d(b,y)^2 ≤ E_w(y)` for every `y`.
The proof is by contradiction with the explicit parameter `t = δ / (2 (D + δ))`,
where `D = d(b,y)^2` and `δ` is the assumed strict violation. -/
theorem variance_inequality (d : X → X → ℝ) (z : ι → X) (w : ι → ℝ) (hCN : CN d)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (b : X)
    (hmin : ∀ y, E d z w b ≤ E d z w y) (y : X) :
    E d z w b + d b y ^ 2 ≤ E d z w y := by
  by_contra h
  push_neg at h
  set D := d b y ^ 2 with hD
  set δ := E d z w b + D - E d z w y with hδ
  have hD0 : 0 ≤ D := sq_nonneg _
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hden : 0 < 2 * (D + δ) := by linarith
  set t := δ / (2 * (D + δ)) with ht
  have ht0 : 0 < t := div_pos hδ0 hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hteq : t * (2 * (D + δ)) = δ := div_mul_cancel₀ δ (ne_of_gt hden)
  obtain ⟨m, hm⟩ := interp_sum d z w hCN hw hsum b y t ht0 ht1
  have hbm := hmin m
  have hprod : 0 ≤ t * ((E d z w y - E d z w b) - (1 - t) * D) := by
    nlinarith
  have hX : 0 ≤ (E d z w y - E d z w b) - (1 - t) * D := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_neg_of_pos_of_neg ht0 hc]
  -- `hX` gives `δ ≤ t * D`, while `hteq` gives `t * D < δ`.
  have htd : 0 < t * δ := mul_pos ht0 hδ0
  nlinarith

/- Scope: two-barycenter bound (eq:lip). For two probability vectors `w`, `w'`,
let `b` minimize `E_w` and `b'` minimize `E_{w'}`, with `d` symmetric and (CN).
Then `2 d(b,b')^2 ≤ ∑ i, (w' i - w i) (f_i(b) - f_i(b'))`, where
`f_i(x) = d(x, z i)^2`. The proof applies `variance_inequality` in both orders. -/
theorem two_barycenter_bound (d : X → X → ℝ) (z : ι → X) (hCN : CN d)
    (hsymm : ∀ x y : X, d x y = d y x)
    (w w' : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hw' : ∀ i, 0 ≤ w' i) (hsum' : ∑ i, w' i = 1)
    (b b' : X) (hmin : ∀ y, E d z w b ≤ E d z w y)
    (hmin' : ∀ y, E d z w' b' ≤ E d z w' y) :
    2 * d b b' ^ 2 ≤ ∑ i, (w' i - w i) * (d b (z i) ^ 2 - d b' (z i) ^ 2) := by
  have h1 := variance_inequality d z w hCN hw hsum b hmin b'
  have h2 := variance_inequality d z w' hCN hw' hsum' b' hmin' b
  rw [hsymm b' b] at h2
  unfold E at h1 h2
  have expand : ∑ i, (w' i - w i) * (d b (z i) ^ 2 - d b' (z i) ^ 2)
      = ∑ i, w' i * d b (z i) ^ 2 - ∑ i, w' i * d b' (z i) ^ 2
        - ∑ i, w i * d b (z i) ^ 2 + ∑ i, w i * d b' (z i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [expand]
  linarith

end CrossBarycenter

#print axioms CrossBarycenter.variance_inequality
#print axioms CrossBarycenter.two_barycenter_bound
