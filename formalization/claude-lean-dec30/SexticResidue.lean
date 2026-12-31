import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SexticResidue

Residue pullback coefficients at fixed `x` (so `a` is constant).

* `t` is the coordinate on the line.
* `v` satisfies `v^N = t^ell * (t - 1)`.
* `v'` is the derivative variable from the differentiated equation
  `N * v^(N-1) * v' = ell * t^(ell-1) * (t-1) + t^ell`.
* `u = a / v`, with derivative `u' = -(a * v') / v^2` (since `a' = 0`).
* `h = t * u^(N/ell)`, and `h'` is given by the product rule.

The theorems below prove `ell * (t - 1) * h' = -h`. They then prove the
coefficient identities of the two residue forms against `dt`.

* Case `N = 14`, `ell = 7`, `y = h^4 / u`:
  `h' / y = -(1/7) * t^4 / (a^5 * v^9)`.
* Case `N = 9`, `ell = 3`, `z = h / u`:
  `h' / (h * z^2) = -(1/3) * t / (a^4 * v^5)`.

All cancellations are justified by the explicit nonvanishing hypotheses
`a ≠ 0` and `v ≠ 0`. From the curve equation these imply `t ≠ 0` and
`t ≠ 1`.
-/

namespace SexticResidue

-- Scope: case N = 14, ell = 7. Derives 7(t-1)h' = -h and the residue
-- coefficient identity h'/y = -(1/7) t^4/(a^5 v^9) with y = h^4/u.
theorem residue_N14 {F : Type*} [Field F] [CharZero F]
    (a v t v' u u' h h' : F) (ha : a ≠ 0) (hv : v ≠ 0)
    (hcurve : v ^ 14 = t ^ 7 * (t - 1))
    (hdiff : 14 * v ^ 13 * v' = 7 * t ^ 6 * (t - 1) + t ^ 7)
    (hu : u = a / v) (hu' : u' = -(a * v') / v ^ 2)
    (hh : h = t * u ^ 2) (hh' : h' = u ^ 2 + t * (2 * u * u')) :
    7 * (t - 1) * h' = -h ∧
      h' / (h ^ 4 / u) = -(1 / 7) * (t ^ 4 / (a ^ 5 * v ^ 9)) := by
  have h7 : (7 : F) ≠ 0 := by norm_num
  have h0 : t ^ 7 * (t - 1) ≠ 0 := by
    rw [← hcurve]; exact pow_ne_zero _ hv
  have ht : t ≠ 0 := fun h => h0 (by rw [h]; ring)
  have ht1 : t - 1 ≠ 0 := fun h => h0 (by rw [h]; ring)
  -- key relation, from the curve and the differentiated equation
  have hK0 : v ^ 13 * ((8 * t - 7) * v - 14 * t * (t - 1) * v') = 0 := by
    linear_combination (8 * t - 7) * hcurve - t * (t - 1) * hdiff
  have hK : (8 * t - 7) * v - 14 * t * (t - 1) * v' = 0 := by
    rcases mul_eq_zero.mp hK0 with h1 | h1
    · exact absurd h1 (pow_ne_zero _ hv)
    · exact h1
  have huv : u * v = a := by
    rw [hu]; field_simp
  have hu'v : u' * v ^ 2 = -a * v' := by
    rw [hu']; field_simp
  have hG : v ^ 3 * (7 * (t - 1) * (u ^ 2 + t * (2 * u * u')) + t * u ^ 2) = 0 := by
    linear_combination ((8 * t - 7) * v * (u * v + a) + 14 * t * (t - 1) * (u' * v ^ 2)) * huv
      + 14 * t * (t - 1) * a * hu'v + a ^ 2 * hK
  have hE : 7 * (t - 1) * (u ^ 2 + t * (2 * u * u')) + t * u ^ 2 = 0 := by
    rcases mul_eq_zero.mp hG with h1 | h1
    · exact absurd h1 (pow_ne_zero _ hv)
    · exact h1
  have first : 7 * (t - 1) * h' = -h := by
    rw [hh, hh']; linear_combination hE
  refine ⟨first, ?_⟩
  have hh'' : h' = -h / (7 * (t - 1)) := by
    rw [eq_div_iff (mul_ne_zero h7 ht1)]; linear_combination first
  have hR : t ^ 4 / (a ^ 5 * v ^ 9) = v ^ 5 / (a ^ 5 * t ^ 3 * (t - 1)) := by
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 5 ha) (pow_ne_zero 9 hv))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 ha) (pow_ne_zero 3 ht)) ht1)]
    linear_combination (-a ^ 5) * hcurve
  rw [hh'', hR, hh, hu]
  field_simp <;> ring

-- Scope: case N = 9, ell = 3. Derives 3(t-1)h' = -h and the residue
-- coefficient identity h'/(h z^2) = -(1/3) t/(a^4 v^5) with z = h/u.
theorem residue_N9 {F : Type*} [Field F] [CharZero F]
    (a v t v' u u' h h' : F) (ha : a ≠ 0) (hv : v ≠ 0)
    (hcurve : v ^ 9 = t ^ 3 * (t - 1))
    (hdiff : 9 * v ^ 8 * v' = 3 * t ^ 2 * (t - 1) + t ^ 3)
    (hu : u = a / v) (hu' : u' = -(a * v') / v ^ 2)
    (hh : h = t * u ^ 3) (hh' : h' = u ^ 3 + t * (3 * u ^ 2 * u')) :
    3 * (t - 1) * h' = -h ∧
      h' / (h * (h / u) ^ 2) = -(1 / 3) * (t / (a ^ 4 * v ^ 5)) := by
  have h3 : (3 : F) ≠ 0 := by norm_num
  have h0 : t ^ 3 * (t - 1) ≠ 0 := by
    rw [← hcurve]; exact pow_ne_zero _ hv
  have ht : t ≠ 0 := fun h => h0 (by rw [h]; ring)
  have ht1 : t - 1 ≠ 0 := fun h => h0 (by rw [h]; ring)
  have hK0 : v ^ 8 * ((4 * t - 3) * v - 9 * t * (t - 1) * v') = 0 := by
    linear_combination (4 * t - 3) * hcurve - t * (t - 1) * hdiff
  have hK : (4 * t - 3) * v - 9 * t * (t - 1) * v' = 0 := by
    rcases mul_eq_zero.mp hK0 with h1 | h1
    · exact absurd h1 (pow_ne_zero _ hv)
    · exact h1
  have huv : u * v = a := by
    rw [hu]; field_simp
  have hu'v : u' * v ^ 2 = -a * v' := by
    rw [hu']; field_simp
  have hG : v ^ 4 * (3 * (t - 1) * (u ^ 3 + t * (3 * u ^ 2 * u')) + t * u ^ 3) = 0 := by
    linear_combination ((4 * t - 3) * v * ((u * v) ^ 2 + (u * v) * a + a ^ 2)
        + 9 * t * (t - 1) * (u * v + a) * (u' * v ^ 2)) * huv
      + 9 * t * (t - 1) * a ^ 2 * hu'v + a ^ 3 * hK
  have hE : 3 * (t - 1) * (u ^ 3 + t * (3 * u ^ 2 * u')) + t * u ^ 3 = 0 := by
    rcases mul_eq_zero.mp hG with h1 | h1
    · exact absurd h1 (pow_ne_zero _ hv)
    · exact h1
  have first : 3 * (t - 1) * h' = -h := by
    rw [hh, hh']; linear_combination hE
  refine ⟨first, ?_⟩
  have hh'' : h' = -h / (3 * (t - 1)) := by
    rw [eq_div_iff (mul_ne_zero h3 ht1)]; linear_combination first
  have hR : t / (a ^ 4 * v ^ 5) = v ^ 4 / (a ^ 4 * t ^ 2 * (t - 1)) := by
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 ha) (pow_ne_zero 5 hv))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 ha) (pow_ne_zero 2 ht)) ht1)]
    linear_combination (-a ^ 4) * hcurve
  rw [hh'', hR, hh, hu]
  field_simp <;> ring

end SexticResidue

#print axioms SexticResidue.residue_N14
#print axioms SexticResidue.residue_N9
