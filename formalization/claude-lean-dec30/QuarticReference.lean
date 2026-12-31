import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QuarticReference

Pure algebra behind Sections 19–20: the double-cover equations for N = 10, 8,
their explicit inverse (recovery) when denominators do not vanish, the elliptic
Weierstrass map, the degree-twelve model of `C`, and the differential coefficient.
No surfaces, smoothness or Hodge theory are formalized; the value `F` stands for
`f(x)` (any field element), so no hypothesis replaces the curve equations.
The recovery statements divide by 2, so they assume `(2 : K) ≠ 0`.
-/

namespace QuarticReference

variable {K : Type*} [Field K]

/-! ## N = 10 -/

-- Scope: substitution a = u v, v^10 = t(t-1), a^10 = f(x), w = u², R = (2t-1)u^5, S = R
-- gives R² = u^10 + 4 f(x) and S² = w^5 + 4 f(x).
theorem double_cover_N10 (a v u t F w R S : K) (ha : a = u * v)
    (hv : v ^ 10 = t * (t - 1)) (hf : a ^ 10 = F) (hw : w = u ^ 2)
    (hR : R = (2 * t - 1) * u ^ 5) (hS : S = R) :
    R ^ 2 = u ^ 10 + 4 * F ∧ S ^ 2 = w ^ 5 + 4 * F := by
  subst ha hw hR hS
  constructor
  · linear_combination (-4 * u ^ 10) * hv + 4 * hf
  · linear_combination (-4 * u ^ 10) * hv + 4 * hf

-- Scope: explicit recovery for N = 10 (char ≠ 2) from (w, x, S) with S² = w^5 + 4F,
-- a choice u ≠ 0 with u² = w, t = (S/u^5 + 1)/2, and any v with v^10 = t(t-1).
theorem recovery_N10 (w F S u t : K) (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hw : u ^ 2 = w)
    (hS : S ^ 2 = w ^ 5 + 4 * F) (ht : t = (S / u ^ 5 + 1) / 2) :
    (2 * t - 1) * u ^ 5 = S ∧ t * (t - 1) * u ^ 10 = F ∧ t * (t - 1) = F / u ^ 10 ∧
      ∀ v : K, v ^ 10 = t * (t - 1) → (u * v) ^ 10 = F := by
  have hq : S / u ^ 5 * u ^ 5 = S := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self (pow_ne_zero 5 hu), mul_one]
  have h2t : 2 * t = S / u ^ 5 + 1 := by
    rw [ht, mul_comm, div_mul_eq_mul_div, mul_div_assoc, div_self h2, mul_one]
  have h1 : 2 * t - 1 = S / u ^ 5 := by rw [h2t]; ring
  have hS' : (S / u ^ 5 * u ^ 5) ^ 2 = (u ^ 2) ^ 5 + 4 * F := by
    rw [hq, hw]; exact hS
  have h4 : (2 * 2) * (t * (t - 1) * u ^ 10) = (2 * 2) * F := by
    linear_combination (2 * t + S / u ^ 5 - 1) * u ^ 10 * h2t + hS'
  have h2' : t * (t - 1) * u ^ 10 = F := mul_left_cancel₀ (mul_ne_zero h2 h2) h4
  refine ⟨?_, h2', ?_, ?_⟩
  · rw [h1]; exact hq
  · rw [eq_div_iff (pow_ne_zero 10 hu)]; exact h2'
  · intro v hv
    linear_combination u ^ 10 * hv + h2'

/-! ## N = 8 -/

-- Scope: substitution a = u v, v^8 = t(t-1), a^8 = f(x), w = u², R = (2t-1)u^4, S = uR
-- gives R² = u^8 + 4 f(x) and S² = w^5 + 4 w f(x).
theorem double_cover_N8 (a v u t F w R S : K) (ha : a = u * v)
    (hv : v ^ 8 = t * (t - 1)) (hf : a ^ 8 = F) (hw : w = u ^ 2)
    (hR : R = (2 * t - 1) * u ^ 4) (hS : S = u * R) :
    R ^ 2 = u ^ 8 + 4 * F ∧ S ^ 2 = w ^ 5 + 4 * w * F := by
  subst ha hw hR hS
  constructor
  · linear_combination (-4 * u ^ 8) * hv + 4 * hf
  · linear_combination (-4 * u ^ 10) * hv + 4 * u ^ 2 * hf

-- Scope: explicit recovery for N = 8 (char ≠ 2) from (w, x, S) with S² = w^5 + 4wF,
-- a choice u ≠ 0 with u² = w, R = S/u, t = (R/u^4 + 1)/2, any v with v^8 = t(t-1).
theorem recovery_N8 (w F S u R t : K) (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hw : u ^ 2 = w)
    (hS : S ^ 2 = w ^ 5 + 4 * w * F) (hR : R = S / u) (ht : t = (R / u ^ 4 + 1) / 2) :
    u * R = S ∧ (2 * t - 1) * u ^ 4 = R ∧ t * (t - 1) * u ^ 8 = F ∧
      t * (t - 1) = F / u ^ 8 ∧ ∀ v : K, v ^ 8 = t * (t - 1) → (u * v) ^ 8 = F := by
  have huR : u * R = S := by
    rw [hR, mul_comm, div_mul_eq_mul_div, mul_div_assoc, div_self hu, mul_one]
  have hqR : R / u ^ 4 * u ^ 4 = R := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self (pow_ne_zero 4 hu), mul_one]
  have hS2 : (u * R) ^ 2 = (u ^ 2) ^ 5 + 4 * u ^ 2 * F := by
    rw [huR, hw]; exact hS
  have h0 : u ^ 2 * (R ^ 2 - u ^ 8 - 4 * F) = 0 := by linear_combination hS2
  have hR2 : R ^ 2 = u ^ 8 + 4 * F := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero 2 hu)
    · linear_combination h
  have hR2' : (R / u ^ 4 * u ^ 4) ^ 2 = u ^ 8 + 4 * F := by rw [hqR]; exact hR2
  have h2t : 2 * t = R / u ^ 4 + 1 := by
    rw [ht, mul_comm, div_mul_eq_mul_div, mul_div_assoc, div_self h2, mul_one]
  have h1 : 2 * t - 1 = R / u ^ 4 := by rw [h2t]; ring
  have h4 : (2 * 2) * (t * (t - 1) * u ^ 8) = (2 * 2) * F := by
    linear_combination (2 * t + R / u ^ 4 - 1) * u ^ 8 * h2t + hR2'
  have h2' : t * (t - 1) * u ^ 8 = F := mul_left_cancel₀ (mul_ne_zero h2 h2) h4
  refine ⟨huR, ?_, h2', ?_, ?_⟩
  · rw [h1]; exact hqR
  · rw [eq_div_iff (pow_ne_zero 8 hu)]; exact h2'
  · intro v hv
    linear_combination u ^ 8 * hv + h2'

/-! ## Conductor twelve -/

-- Scope: the map X = v²x, Y = v³y sends C : v^6 = s∏(s²-a_i) and E : y² = x³+1
-- into Y² = X³ + s∏(s²-a_i).
theorem weierstrass_map (a : Fin 5 → K) (s v x y : K)
    (hC : v ^ 6 = s * ∏ i, (s ^ 2 - a i)) (hE : y ^ 2 = x ^ 3 + 1) :
    (v ^ 3 * y) ^ 2 = (v ^ 2 * x) ^ 3 + s * ∏ i, (s ^ 2 - a i) := by
  linear_combination v ^ 6 * hE + hC

-- Scope: coefficient of the pullback of ds ∧ dX / Y: v²/(v³y) = 1/(vy)
-- (the term with ds ∧ dv vanishes on the curve C).
theorem two_form_coefficient (v y : K) (hv : v ≠ 0) (hy : y ≠ 0) :
    v ^ 2 / (v ^ 3 * y) = 1 / (v * y) := by
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hv) hy) (mul_ne_zero hv hy)]
  ring

-- Scope: with u = s², v^6 = s∏(s²-a_i) implies v^12 = u∏(u-a_i)², and s = v^6/∏(u-a_i)
-- when the product is nonzero.
theorem degree_twelve (a : Fin 5 → K) (s v u : K) (hu : u = s ^ 2)
    (hC : v ^ 6 = s * ∏ i, (s ^ 2 - a i)) :
    v ^ 12 = u * ∏ i, (u - a i) ^ 2 ∧
      ((∏ i, (u - a i)) ≠ 0 → s = v ^ 6 / ∏ i, (u - a i)) := by
  subst hu
  constructor
  · rw [Finset.prod_pow]
    calc v ^ 12 = (v ^ 6) ^ 2 := by ring
      _ = _ := by rw [hC]; ring
  · intro hP
    rw [eq_div_iff hP]
    exact hC.symm

-- Scope: differential coefficient. With u = s², du = 2s ds (chain rule) and
-- v^6 = s∏(s²-a_i), after cancelling: ∏(u-a_i) du / (2v^7) = ds / v (char ≠ 2, v ≠ 0).
theorem differential_coefficient (a : Fin 5 → K) (s v u ds du : K)
    (h2 : (2 : K) ≠ 0) (hv : v ≠ 0) (hu : u = s ^ 2) (hdu : du = 2 * s * ds)
    (hC : v ^ 6 = s * ∏ i, (s ^ 2 - a i)) :
    (∏ i, (u - a i)) * du / (2 * v ^ 7) = ds / v := by
  subst hu hdu
  rw [div_eq_div_iff (mul_ne_zero h2 (pow_ne_zero 7 hv)) hv]
  linear_combination (-2 * ds * v) * hC

end QuarticReference

#print axioms QuarticReference.double_cover_N10
#print axioms QuarticReference.recovery_N10
#print axioms QuarticReference.double_cover_N8
#print axioms QuarticReference.recovery_N8
#print axioms QuarticReference.weierstrass_map
#print axioms QuarticReference.two_form_coefficient
#print axioms QuarticReference.degree_twelve
#print axioms QuarticReference.differential_coefficient
