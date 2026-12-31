import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQDeficitNorm

The quantitative renorming step from Nilsson's "Renorming" section.
Two norms on a real vector space are abstracted as functions `N Q : V → ℝ`
satisfying the triangle inequality, absolute homogeneity and definiteness.
Nonnegativity, `N 0 = 0`, symmetry and the reverse triangle inequality are
derived below. They are not assumed.
-/

namespace MQDeficitNorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A norm on a real vector space, given as a bare function. -/
structure IsNormFn (N : V → ℝ) : Prop where
  triangle : ∀ x y : V, N (x + y) ≤ N x + N y
  smul : ∀ (r : ℝ) (x : V), N (r • x) = |r| * N x
  definite : ∀ x : V, N x = 0 → x = 0

section basic

variable {N : V → ℝ}

lemma map_zero' (hN : IsNormFn N) : N 0 = 0 := by
  simpa using hN.smul 0 0

lemma map_neg' (hN : IsNormFn N) (x : V) : N (-x) = N x := by
  have := hN.smul (-1) x
  rw [neg_one_smul, abs_neg, abs_one, one_mul] at this
  exact this

lemma nonneg' (hN : IsNormFn N) (x : V) : 0 ≤ N x := by
  have h1 := hN.triangle x (-x)
  rw [show x + -x = (0 : V) by abel, map_zero' hN] at h1
  have h2 := map_neg' hN x
  linarith

lemma map_sub_comm' (hN : IsNormFn N) (x y : V) : N (x - y) = N (y - x) := by
  rw [← neg_sub, map_neg' hN]

lemma pos_of_ne' (hN : IsNormFn N) {x : V} (hx : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (nonneg' hN x) (fun h => hx (hN.definite x h.symm))

lemma normalize' (hN : IsNormFn N) {x : V} (h : 0 < N x) :
    N ((N x)⁻¹ • x) = 1 := by
  rw [hN.smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

lemma smul_back' {a : ℝ} (h : a ≠ 0) (x : V) : a • (a⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

end basic

/-- Core of the deficit estimate, with explicit lengths `a, b` and unit directions. -/
lemma deficit_core {Q : V → ℝ} (hQ : IsNormFn Q) (a b : ℝ) (u v : V)
    (ha : 0 < a) (hb : 0 < b) (hu : Q u = 1) (hv : Q v = 1) :
    min a b * (2 - Q (u + v)) ≤ a + b - Q (a • u + b • v) := by
  rcases le_total a b with hab | hab
  · have e : a • u + b • v = a • (u + v) + (b - a) • v := by
      rw [smul_add, sub_smul]; abel
    have t := hQ.triangle (a • (u + v)) ((b - a) • v)
    have s1 : Q (a • (u + v)) = a * Q (u + v) := by rw [hQ.smul, abs_of_pos ha]
    have s2 : Q ((b - a) • v) = b - a := by
      rw [hQ.smul, abs_of_nonneg (sub_nonneg.mpr hab), hv, mul_one]
    rw [min_eq_left hab, e]
    have e2 : a * (2 - Q (u + v)) = 2 * a - a * Q (u + v) := by ring
    rw [e2]
    linarith
  · have e : a • u + b • v = b • (u + v) + (a - b) • u := by
      rw [smul_add, sub_smul]; abel
    have t := hQ.triangle (b • (u + v)) ((a - b) • u)
    have s1 : Q (b • (u + v)) = b * Q (u + v) := by rw [hQ.smul, abs_of_pos hb]
    have s2 : Q ((a - b) • u) = a - b := by
      rw [hQ.smul, abs_of_nonneg (sub_nonneg.mpr hab), hu, mul_one]
    rw [min_eq_right hab, e]
    have e2 : b * (2 - Q (u + v)) = 2 * b - b * Q (u + v) := by ring
    rw [e2]
    linarith

/-- Scope: Step 1. Triangle deficit of a norm `Q` against the normalized directions,
for nonzero `x, y`:
`Q x + Q y - Q (x+y) ≥ min (Q x) (Q y) * (2 - Q (x/Q x + y/Q y))`. -/
theorem deficit_ge {Q : V → ℝ} (hQ : IsNormFn Q) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    min (Q x) (Q y) * (2 - Q ((Q x)⁻¹ • x + (Q y)⁻¹ • y)) ≤ Q x + Q y - Q (x + y) := by
  have ha := pos_of_ne' hQ hx
  have hb := pos_of_ne' hQ hy
  have h := deficit_core hQ (Q x) (Q y) ((Q x)⁻¹ • x) ((Q y)⁻¹ • y) ha hb
    (normalize' hQ ha) (normalize' hQ hb)
  rw [smul_back' ha.ne', smul_back' hb.ne'] at h
  exact h

/-- Core of Step 2: `N (a u - b v) ≤ 2 a N (u - v)` when `N u = 1/a` and `N v = 1/b`. -/
lemma sub_core {N : V → ℝ} (hN : IsNormFn N) (a b : ℝ) (u v : V)
    (ha : 0 < a) (hb : 0 < b) (hu : N u = a⁻¹) (hv : N v = b⁻¹) :
    N (a • u - b • v) ≤ 2 * a * N (u - v) := by
  have e : a • u - b • v = a • (u - v) + (a - b) • v := by
    rw [smul_sub, sub_smul]; abel
  have t := hN.triangle (a • (u - v)) ((a - b) • v)
  have s1 : N (a • (u - v)) = a * N (u - v) := by rw [hN.smul, abs_of_pos ha]
  have key : (a - b) * b⁻¹ = a * (b⁻¹ - a⁻¹) := by
    rw [sub_mul, mul_sub, mul_inv_cancel₀ hb.ne', mul_inv_cancel₀ ha.ne']
  have s2 : N ((a - b) • v) = a * |b⁻¹ - a⁻¹| := by
    rw [hN.smul, hv]
    calc |a - b| * b⁻¹ = |(a - b) * b⁻¹| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hb)]
      _ = |a * (b⁻¹ - a⁻¹)| := by rw [key]
      _ = a * |b⁻¹ - a⁻¹| := by rw [abs_mul, abs_of_pos ha]
  -- reverse triangle inequality, derived from the triangle inequality
  have rev : |b⁻¹ - a⁻¹| ≤ N (u - v) := by
    rw [abs_le]
    constructor
    · have t1 := hN.triangle (u - v) v
      rw [sub_add_cancel] at t1
      linarith
    · have t2 := hN.triangle (v - u) u
      rw [sub_add_cancel] at t2
      have := map_sub_comm' hN v u
      linarith
  have m := mul_le_mul_of_nonneg_left rev ha.le
  rw [e]
  linarith

/-- Scope: Step 2. If `N x = N y = 1` and `c * N ≤ Q ≤ N` with `c > 0`, then
`N (x - y) ≤ (2/c) * Q (x/Q x - y/Q y)`. -/
theorem norm_sub_le {N Q : V → ℝ} (hN : IsNormFn N) (hQ : IsNormFn Q) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z, c * N z ≤ Q z) (hup : ∀ z, Q z ≤ N z) {x y : V}
    (hx1 : N x = 1) (hy1 : N y = 1) :
    N (x - y) ≤ (2 / c) * Q ((Q x)⁻¹ • x - (Q y)⁻¹ • y) := by
  have ha : c ≤ Q x := by have := hlow x; rw [hx1, mul_one] at this; exact this
  have hb : c ≤ Q y := by have := hlow y; rw [hy1, mul_one] at this; exact this
  have ha1 : Q x ≤ 1 := by have := hup x; rwa [hx1] at this
  have apos : 0 < Q x := lt_of_lt_of_le hc ha
  have bpos : 0 < Q y := lt_of_lt_of_le hc hb
  have hu : N ((Q x)⁻¹ • x) = (Q x)⁻¹ := by
    rw [hN.smul, abs_of_pos (inv_pos.mpr apos), hx1, mul_one]
  have hv : N ((Q y)⁻¹ • y) = (Q y)⁻¹ := by
    rw [hN.smul, abs_of_pos (inv_pos.mpr bpos), hy1, mul_one]
  have h := sub_core hN (Q x) (Q y) _ _ apos bpos hu hv
  rw [smul_back' apos.ne', smul_back' bpos.ne'] at h
  have hn := nonneg' hN ((Q x)⁻¹ • x - (Q y)⁻¹ • y)
  have h1 := mul_nonneg (sub_nonneg.mpr ha1) hn
  have h2 : 2 * N ((Q x)⁻¹ • x - (Q y)⁻¹ • y)
      ≤ 2 / c * Q ((Q x)⁻¹ • x - (Q y)⁻¹ • y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [hlow ((Q x)⁻¹ • x - (Q y)⁻¹ • y)]
  linarith

/-- Scope: Step 3, explicit modulus. Assume the `Q`-sphere gap: unit vectors of `Q`
at `Q`-distance at least `c ε / 2` satisfy `Q (u+v) ≤ 2 - δ (c ε / 2)`, with
`δ (c ε / 2) ≥ 0`. Then for `N x = N y = 1` with `N (x - y) ≥ ε` the `Q`-triangle
deficit is at least `c * δ (c ε / 2)`. -/
theorem modulus {N Q : V → ℝ} (hN : IsNormFn N) (hQ : IsNormFn Q) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z, c * N z ≤ Q z) (hup : ∀ z, Q z ≤ N z) (δ : ℝ → ℝ) (ε : ℝ)
    (hgap : ∀ u v : V, Q u = 1 → Q v = 1 → c * ε / 2 ≤ Q (u - v) →
      Q (u + v) ≤ 2 - δ (c * ε / 2))
    (hδ : 0 ≤ δ (c * ε / 2)) {x y : V} (hx1 : N x = 1) (hy1 : N y = 1)
    (hε : ε ≤ N (x - y)) :
    c * δ (c * ε / 2) ≤ Q x + Q y - Q (x + y) := by
  have ha : c ≤ Q x := by have := hlow x; rw [hx1, mul_one] at this; exact this
  have hb : c ≤ Q y := by have := hlow y; rw [hy1, mul_one] at this; exact this
  have apos : 0 < Q x := lt_of_lt_of_le hc ha
  have bpos : 0 < Q y := lt_of_lt_of_le hc hb
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero' hN] at hx1; norm_num at hx1
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero' hN] at hy1; norm_num at hy1
  have hs := norm_sub_le hN hQ hc hlow hup hx1 hy1
  have hq : c * ε / 2 ≤ Q ((Q x)⁻¹ • x - (Q y)⁻¹ • y) := by
    have h3 := le_trans hε hs
    rw [div_mul_eq_mul_div, le_div_iff₀ hc] at h3
    linarith
  have hg := hgap _ _ (normalize' hQ apos) (normalize' hQ bpos) hq
  have hd := deficit_ge hQ hx0 hy0
  have hm : c ≤ min (Q x) (Q y) := le_min ha hb
  have hm0 : 0 ≤ min (Q x) (Q y) := le_trans hc.le hm
  have k1 := mul_le_mul_of_nonneg_left
    (show δ (c * ε / 2) ≤ 2 - Q ((Q x)⁻¹ • x + (Q y)⁻¹ • y) by linarith) hm0
  have k2 := mul_le_mul_of_nonneg_right hm hδ
  linarith

/-- Scope: the same modulus transferred to the renorming `N + h Q` with `h ≥ 0`
(its triangle deficit is at least `h * c * δ (c ε / 2)`). -/
theorem modulus_renorm {N Q : V → ℝ} (hN : IsNormFn N) (hQ : IsNormFn Q) {c : ℝ}
    (hc : 0 < c) (hlow : ∀ z, c * N z ≤ Q z) (hup : ∀ z, Q z ≤ N z) (δ : ℝ → ℝ) (ε : ℝ)
    (hgap : ∀ u v : V, Q u = 1 → Q v = 1 → c * ε / 2 ≤ Q (u - v) →
      Q (u + v) ≤ 2 - δ (c * ε / 2))
    (hδ : 0 ≤ δ (c * ε / 2)) {h : ℝ} (hh : 0 ≤ h) {x y : V}
    (hx1 : N x = 1) (hy1 : N y = 1) (hε : ε ≤ N (x - y)) :
    h * c * δ (c * ε / 2) ≤
      (N x + h * Q x) + (N y + h * Q y) - (N (x + y) + h * Q (x + y)) := by
  have hm := modulus hN hQ hc hlow hup δ ε hgap hδ hx1 hy1 hε
  have k := mul_le_mul_of_nonneg_left hm hh
  have t := hN.triangle x y
  linarith

end MQDeficitNorm

#print axioms MQDeficitNorm.deficit_ge
#print axioms MQDeficitNorm.norm_sub_le
#print axioms MQDeficitNorm.modulus
#print axioms MQDeficitNorm.modulus_renorm
