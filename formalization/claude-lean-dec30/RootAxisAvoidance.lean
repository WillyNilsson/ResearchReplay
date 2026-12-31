import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Root axis avoidance: the binary-plane step

This file formalizes the step of the root-exclusion argument in the
manuscript where `v₀` is nonzero and null in `K` modulo `p`. The argument then
says that `η ⊥ v₀` forces `η` to be proportional to `v₀`, hence isotropic, so
`c ≡ b² H` modulo `p`. This contradicts `c / H` being a nonsquare.

We work over an arbitrary field `F`, which stands in for `𝔽_p`.

* `genQ a b d` is the general symmetric binary form `a x² + 2 b x y + d y²`.
* `genB a b d` is its symmetric bilinear form, so `genB v v = genQ v`.
* The form is nondegenerate when `a d - b² ≠ 0`.

The general result uses the determinant identity
`B(v,v) B(w,w) - B(v,w)² = (a d - b²) (v₁ w₂ - v₂ w₁)²`.

The split forms are special cases.
* `x y` uses `a = d = 0` and `b = 1/2`. This needs `(2 : F) ≠ 0`.
* `2 x y` uses `a = d = 0` and `b = 1`. Here no characteristic hypothesis is
  needed, since perpendicularity is taken with respect to the polar form
  `v₁ w₂ + w₁ v₂`.

The Chebotarev and CRT parts of the manuscript, which choose the primes and
`v₀`, are not in scope here.
-/

namespace RootAxisAvoidance

variable {F : Type*} [Field F]

/-- General symmetric binary quadratic form `a x² + 2 b x y + d y²`. -/
def genQ (a b d : F) (v : F × F) : F := a * v.1 ^ 2 + 2 * b * v.1 * v.2 + d * v.2 ^ 2

/-- The associated symmetric bilinear form. -/
def genB (a b d : F) (v w : F × F) : F :=
  a * v.1 * w.1 + b * (v.1 * w.2 + v.2 * w.1) + d * v.2 * w.2

lemma genQ_eq_genB (a b d : F) (v : F × F) : genQ a b d v = genB a b d v v := by
  simp only [genQ, genB]; ring

/-- The determinant (Gram) identity for a symmetric 2×2 form. -/
lemma det_identity (a b d : F) (v w : F × F) :
    genB a b d v v * genB a b d w w - (genB a b d v w) ^ 2
      = (a * d - b ^ 2) * (v.1 * w.2 - v.2 * w.1) ^ 2 := by
  simp only [genB]; ring

-- Scope: general nondegenerate symmetric binary form over any field. A vector
-- perpendicular to a nonzero isotropic vector is proportional to it and isotropic.
theorem gen_perp (a b d : F) (hdet : a * d - b ^ 2 ≠ 0) (v w : F × F)
    (hv : v ≠ 0) (hiso : genQ a b d v = 0) (hperp : genB a b d v w = 0) :
    (∃ t : F, w.1 = t * v.1 ∧ w.2 = t * v.2) ∧ genQ a b d w = 0 := by
  have hvv : genB a b d v v = 0 := by rw [← genQ_eq_genB]; exact hiso
  have key : (a * d - b ^ 2) * (v.1 * w.2 - v.2 * w.1) ^ 2 = 0 := by
    rw [← det_identity, hvv, hperp]; ring
  have hcross : v.1 * w.2 = v.2 * w.1 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hdet
    · have h' : (v.1 * w.2 - v.2 * w.1) * (v.1 * w.2 - v.2 * w.1) = 0 := by
        rw [← sq]; exact h
      exact sub_eq_zero.mp (mul_self_eq_zero.mp h')
  have ht : ∃ t : F, w.1 = t * v.1 ∧ w.2 = t * v.2 := by
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := by
        intro h2; apply hv; exact Prod.ext h1 h2
      refine ⟨w.2 / v.2, ?_, ?_⟩
      · have hz : v.2 * w.1 = 0 := by rw [← hcross, h1]; ring
        have hw1 : w.1 = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact absurd h h2
          · exact h
        rw [hw1, h1]; ring
      · rw [div_mul_eq_mul_div, mul_div_assoc, div_self h2, mul_one]
    · refine ⟨w.1 / v.1, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, mul_div_assoc, div_self h1, mul_one]
      · rw [div_mul_eq_mul_div, eq_div_iff h1]
        linear_combination hcross
  obtain ⟨t, hx, hy⟩ := ht
  refine ⟨⟨t, hx, hy⟩, ?_⟩
  simp only [genQ] at hiso ⊢
  rw [hx, hy]
  linear_combination t ^ 2 * hiso

-- Scope: root exclusion for a general nondegenerate binary form. If `η ⊥ v`,
-- with `v` nonzero isotropic, `H ≠ 0` and `c / H` a nonsquare, then
-- `c = Q(η) + e² H` is impossible.
theorem gen_no_root (a b d : F) (hdet : a * d - b ^ 2 ≠ 0) (v η : F × F)
    (hv : v ≠ 0) (hiso : genQ a b d v = 0) (hperp : genB a b d v η = 0)
    (c e H : F) (hH : H ≠ 0) (hns : ¬ ∃ s : F, c / H = s ^ 2) :
    c ≠ genQ a b d η + e ^ 2 * H := by
  intro hc
  apply hns
  refine ⟨e, ?_⟩
  have hq := (gen_perp a b d hdet v η hv hiso hperp).2
  rw [hc, hq, zero_add, mul_div_assoc, div_self hH, mul_one]

/-- Split form `x y`. -/
def splitQ (v : F × F) : F := v.1 * v.2

/-- Polar form of `x y` (twice its bilinear form): `v₁ w₂ + w₁ v₂`. -/
def splitB (v w : F × F) : F := v.1 * w.2 + w.1 * v.2

/-- Split form `2 x y`. Its bilinear form is `splitB`. -/
def split2Q (v : F × F) : F := 2 * v.1 * v.2

-- Scope: split plane with form `x y`, characteristic ≠ 2. A vector
-- perpendicular to a nonzero isotropic vector is proportional and isotropic.
theorem split_perp (h2 : (2 : F) ≠ 0) (v w : F × F) (hv : v ≠ 0)
    (hiso : splitQ v = 0) (hperp : splitB v w = 0) :
    (∃ t : F, w.1 = t * v.1 ∧ w.2 = t * v.2) ∧ splitQ w = 0 := by
  have h : (2 : F) * (1 / 2) = 1 := by rw [mul_one_div, div_self h2]
  have hdet : (0 : F) * 0 - (1 / 2) ^ 2 ≠ 0 := by
    intro hh
    exact pow_ne_zero 2 (one_div_ne_zero h2) (by linear_combination -hh)
  have hiso' : genQ 0 (1 / 2) 0 v = 0 := by
    simp only [genQ]; simp only [splitQ] at hiso
    linear_combination hiso + (v.1 * v.2) * h
  have hperp' : genB 0 (1 / 2) 0 v w = 0 := by
    simp only [genB]; simp only [splitB] at hperp
    linear_combination (1 / 2 : F) * hperp
  obtain ⟨ht, hq⟩ := gen_perp 0 (1 / 2) 0 hdet v w hv hiso' hperp'
  refine ⟨ht, ?_⟩
  simp only [genQ] at hq; simp only [splitQ]
  linear_combination hq - (w.1 * w.2) * h

-- Scope: root exclusion in the split plane `x y`, characteristic ≠ 2.
theorem split_no_root (h2 : (2 : F) ≠ 0) (v η : F × F) (hv : v ≠ 0)
    (hiso : splitQ v = 0) (hperp : splitB v η = 0)
    (c e H : F) (hH : H ≠ 0) (hns : ¬ ∃ s : F, c / H = s ^ 2) :
    c ≠ splitQ η + e ^ 2 * H := by
  intro hc
  apply hns
  refine ⟨e, ?_⟩
  have hq := (split_perp h2 v η hv hiso hperp).2
  rw [hc, hq, zero_add, mul_div_assoc, div_self hH, mul_one]

-- Scope: split plane with form `2 x y` and polar form `v₁ w₂ + w₁ v₂`, over any
-- field. A vector perpendicular to a nonzero isotropic vector is proportional
-- and isotropic.
theorem split2_perp (v w : F × F) (hv : v ≠ 0)
    (hiso : split2Q v = 0) (hperp : splitB v w = 0) :
    (∃ t : F, w.1 = t * v.1 ∧ w.2 = t * v.2) ∧ split2Q w = 0 := by
  have hdet : (0 : F) * 0 - 1 ^ 2 ≠ 0 := by norm_num
  have hiso' : genQ 0 1 0 v = 0 := by
    simp only [genQ]; simp only [split2Q] at hiso
    linear_combination hiso
  have hperp' : genB 0 1 0 v w = 0 := by
    simp only [genB]; simp only [splitB] at hperp
    linear_combination hperp
  obtain ⟨ht, hq⟩ := gen_perp 0 1 0 hdet v w hv hiso' hperp'
  refine ⟨ht, ?_⟩
  simp only [genQ] at hq; simp only [split2Q]
  linear_combination hq

-- Scope: root exclusion in the split plane `2 x y`, over any field.
theorem split2_no_root (v η : F × F) (hv : v ≠ 0)
    (hiso : split2Q v = 0) (hperp : splitB v η = 0)
    (c e H : F) (hH : H ≠ 0) (hns : ¬ ∃ s : F, c / H = s ^ 2) :
    c ≠ split2Q η + e ^ 2 * H := by
  intro hc
  apply hns
  refine ⟨e, ?_⟩
  have hq := (split2_perp v η hv hiso hperp).2
  rw [hc, hq, zero_add, mul_div_assoc, div_self hH, mul_one]

end RootAxisAvoidance

#print axioms RootAxisAvoidance.gen_perp
#print axioms RootAxisAvoidance.gen_no_root
#print axioms RootAxisAvoidance.split_perp
#print axioms RootAxisAvoidance.split_no_root
#print axioms RootAxisAvoidance.split2_perp
#print axioms RootAxisAvoidance.split2_no_root
