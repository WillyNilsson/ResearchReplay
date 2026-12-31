import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QErasure: the scalar binary erasure condition

This file formalizes only the scalar part of Theorem `paramlimit`.

* `Y a g x = (1+a) g x^2 / (a + g x)`.
* `estar a g = (1+a) g / (g + 2a)`.

Not formalized here:
* the operator inequalities `Q_b ≥ Y(A_b)`;
* the quantum channel and environment statements;
* the epsilon-limit in the finite-memory witness.

For that witness we only record that its limiting rational value
`1 - a - 2a^2 (D-2)/(g+2a)` equals `e*`. This value uses `B = D-2`.
-/

namespace QErasure

noncomputable def Y (a g x : ℝ) : ℝ := (1 + a) * g * x ^ 2 / (a + g * x)

noncomputable def estar (a g : ℝ) : ℝ := (1 + a) * g / (g + 2 * a)

variable {a g x e D : ℝ}

theorem Y_nonneg (ha : 0 < a) (hg : 0 < g) (hx : 0 ≤ x) : 0 ≤ Y a g x := by
  unfold Y
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hg.le) (sq_nonneg x))
    (by have := mul_nonneg hg.le hx; linarith)

/-- Exact identity: `Y x + Y(1-x) - e*` equals a manifest square over positive factors. -/
theorem key (ha : 0 < a) (hg : 0 < g) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Y a g x + Y a g (1 - x) - estar a g
      = (1 + a) * g * a ^ 2 * (2 * x - 1) ^ 2
          / ((a + g * x) * (a + g * (1 - x)) * (g + 2 * a)) := by
  have hs : 0 < a + g * x := by have := mul_nonneg hg.le hx0; linarith
  have ht : 0 < a + g * (1 - x) := by
    have := mul_nonneg hg.le (sub_nonneg.mpr hx1); linarith
  have hu : 0 < g + 2 * a := by linarith
  unfold Y estar
  rw [div_add_div _ _ hs.ne' ht.ne', div_sub_div _ _ (mul_pos hs ht).ne' hu.ne',
    div_eq_div_iff (mul_pos (mul_pos hs ht) hu).ne' (mul_pos (mul_pos hs ht) hu).ne']
  ring

-- Scope: uniform lower bound `e* ≤ Y(x) + Y(1-x)` on `[0,1]` for `a, g > 0`.
theorem estar_le_sum (ha : 0 < a) (hg : 0 < g) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    estar a g ≤ Y a g x + Y a g (1 - x) := by
  have h := key ha hg hx0 hx1
  have hs : 0 < a + g * x := by have := mul_nonneg hg.le hx0; linarith
  have ht : 0 < a + g * (1 - x) := by
    have := mul_nonneg hg.le (sub_nonneg.mpr hx1); linarith
  have hu : 0 < g + 2 * a := by linarith
  have hnn : 0 ≤ (1 + a) * g * a ^ 2 * (2 * x - 1) ^ 2
      / ((a + g * x) * (a + g * (1 - x)) * (g + 2 * a)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hg.le) (sq_nonneg a))
      (sq_nonneg _)) (mul_pos (mul_pos hs ht) hu).le
  linarith

-- Scope: equality in the bound above holds exactly at `x = 1/2`.
theorem sum_eq_iff (ha : 0 < a) (hg : 0 < g) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    estar a g = Y a g x + Y a g (1 - x) ↔ x = 1 / 2 := by
  have h := key ha hg hx0 hx1
  have hs : 0 < a + g * x := by have := mul_nonneg hg.le hx0; linarith
  have ht : 0 < a + g * (1 - x) := by
    have := mul_nonneg hg.le (sub_nonneg.mpr hx1); linarith
  have hu : 0 < g + 2 * a := by linarith
  constructor
  · intro heq
    have h0 : (1 + a) * g * a ^ 2 * (2 * x - 1) ^ 2
        / ((a + g * x) * (a + g * (1 - x)) * (g + 2 * a)) = 0 := by linarith
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exfalso
        have : 0 < (1 + a) * g * a ^ 2 := mul_pos (mul_pos (by linarith) hg) (pow_pos ha 2)
        linarith
      · have h3 : 2 * x - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
        linarith
    · exfalso
      have := mul_pos (mul_pos hs ht) hu
      linarith
  · intro hx
    have h0 : (1 + a) * g * a ^ 2 * (2 * x - 1) ^ 2
        / ((a + g * x) * (a + g * (1 - x)) * (g + 2 * a)) = 0 := by
      rw [hx]; norm_num
    linarith

-- Scope: for `0 ≤ e ≤ e*`, a flag fraction `f ∈ [0,1]` exists at every `x ∈ [0,1]`.
theorem flag_exists (ha : 0 < a) (hg : 0 < g) (he0 : 0 ≤ e) (he : e ≤ estar a g)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ 1 ∧ e * f ≤ Y a g x ∧ e * (1 - f) ≤ Y a g (1 - x) := by
  have hp := Y_nonneg ha hg hx0
  have hq := Y_nonneg ha hg (sub_nonneg.mpr hx1)
  have hsum := estar_le_sum ha hg hx0 hx1
  have hest : 0 < estar a g := div_pos (mul_pos (by linarith) hg) (by linarith)
  have hS : 0 < Y a g x + Y a g (1 - x) := by linarith
  have heS : e / (Y a g x + Y a g (1 - x)) ≤ 1 := (div_le_one hS).mpr (by linarith)
  have _he0 := he0
  refine ⟨Y a g x / (Y a g x + Y a g (1 - x)), div_nonneg hp hS.le,
    (div_le_one hS).mpr (by linarith), ?_, ?_⟩
  · calc e * (Y a g x / (Y a g x + Y a g (1 - x)))
        = Y a g x * (e / (Y a g x + Y a g (1 - x))) := by ring
      _ ≤ Y a g x * 1 := mul_le_mul_of_nonneg_left heS hp
      _ = Y a g x := mul_one _
  · have h1 : 1 - Y a g x / (Y a g x + Y a g (1 - x))
        = Y a g (1 - x) / (Y a g x + Y a g (1 - x)) := by
      rw [eq_div_iff hS.ne', sub_mul, one_mul, div_mul_cancel₀ _ hS.ne']
      ring
    rw [h1]
    calc e * (Y a g (1 - x) / (Y a g x + Y a g (1 - x)))
        = Y a g (1 - x) * (e / (Y a g x + Y a g (1 - x))) := by ring
      _ ≤ Y a g (1 - x) * 1 := mul_le_mul_of_nonneg_left heS hq
      _ = Y a g (1 - x) := mul_one _

-- Scope: converse; if flag fractions exist for every `x ∈ [0,1]`, then `e ≤ e*`.
theorem flag_converse (ha : 0 < a) (hg : 0 < g)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ f : ℝ, e * f ≤ Y a g x ∧ e * (1 - f) ≤ Y a g (1 - x)) :
    e ≤ estar a g := by
  obtain ⟨f, h1, h2⟩ := h (1 / 2) (by norm_num) (by norm_num)
  have heq := (sum_eq_iff ha hg (x := 1 / 2) (by norm_num) (by norm_num)).mpr rfl
  have : e * f + e * (1 - f) = e := by ring
  linarith

/-- Comparisons for `g = 1 - (D-1)a` with `D ≥ 2` and `a, g > 0`.
We get `g ≤ e* < (1+a)g/(g+a)` and `g ≤ (1+a)g/(g+a)`.
Also `e* = g` holds iff `D = 2`. -/
theorem compare (ha : 0 < a) (hD : 2 ≤ D) (hgdef : g = 1 - (D - 1) * a) (hg : 0 < g) :
    g ≤ estar a g ∧ estar a g < (1 + a) * g / (g + a) ∧
      g ≤ (1 + a) * g / (g + a) ∧ (estar a g = g ↔ D = 2) := by
  have hu : 0 < g + 2 * a := by linarith
  have hga : 0 < g + a := by linarith
  have h1a : 0 < 1 + a := by linarith
  have hgD : 1 - g - a = (D - 2) * a := by rw [hgdef]; ring
  have hg1 : 1 - g = (D - 1) * a := by rw [hgdef]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold estar
    rw [le_div_iff₀ hu]
    have hprod : g * (1 - g - a) = g * ((D - 2) * a) := by rw [hgD]
    nlinarith [mul_nonneg hg.le (mul_nonneg (sub_nonneg.mpr hD) ha.le), hprod]
  · unfold estar
    rw [lt_div_iff₀ hga, div_mul_eq_mul_div, div_lt_iff₀ hu]
    nlinarith [mul_pos (mul_pos h1a hg) ha]
  · rw [le_div_iff₀ hga]
    have hprod : g * (1 - g) = g * ((D - 1) * a) := by rw [hg1]
    nlinarith [mul_nonneg hg.le (mul_nonneg (by linarith : (0:ℝ) ≤ D - 1) ha.le), hprod]
  · constructor
    · intro h
      unfold estar at h
      rw [div_eq_iff hu.ne'] at h
      have h2 : g * ((D - 2) * a) = 0 := by
        rw [← hgD]; linear_combination h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · linarith
        · linarith
    · intro hD2
      unfold estar
      rw [div_eq_iff hu.ne']
      have : g = 1 - a := by rw [hgdef, hD2]; ring
      rw [this]; ring

/-- The limiting value `1 - a - 2a^2 B/(g+2a)` from the finite-memory witness, with
`B = D - 2`, is exactly `e*`. The Schur-complement and epsilon-limit steps are not
formalized; only this rational-function identity is. -/
theorem obstruction_value (ha : 0 < a) (hgdef : g = 1 - (D - 1) * a) (hg : 0 < g) :
    1 - a - 2 * a ^ 2 * (D - 2) / (g + 2 * a) = estar a g := by
  have hu : 0 < g + 2 * a := by linarith
  unfold estar
  rw [eq_div_iff hu.ne', sub_mul, div_mul_cancel₀ _ hu.ne', hgdef]
  ring

end QErasure

#print axioms QErasure.estar_le_sum
#print axioms QErasure.sum_eq_iff
#print axioms QErasure.flag_exists
#print axioms QErasure.flag_converse
#print axioms QErasure.compare
#print axioms QErasure.obstruction_value
