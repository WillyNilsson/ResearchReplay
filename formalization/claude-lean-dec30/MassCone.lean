-- Module: MassCone
-- Abstract bilinear version of the singular normalization (mass.tex, lines 315–321).

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MassCone

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For a symmetric, positive semidefinite bilinear form `A`, an isotropic vector
(`A x x = 0`) lies in the radical: `A x y = 0` for all `y`.
Proved by testing the quadratic `t ↦ A (x + t y) (x + t y) ≥ 0` directly. -/
theorem radical_of_isotropic (A : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, A x y = A y x) (hnn : ∀ x, 0 ≤ A x x)
    {x : V} (hx : A x x = 0) (y : V) : A x y = 0 := by
  have hr0 : 0 ≤ A y y := hnn y
  have hne : A y y + 1 ≠ 0 := by
    have : (0:ℝ) < A y y + 1 := by linarith
    exact ne_of_gt this
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (A y y + 1) = -(A x y) :=
    ⟨-(A x y) / (A y y + 1), by field_simp⟩
  have h := hnn (x + t • y)
  have hexp : A (x + t • y) (x + t • y)
      = A x x + t * A x y + t * A y x + t * t * A y y := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hx, hsymm y x] at h
  have e : 0 + t * A x y + t * A x y + t * t * A y y = -(t * t * (A y y + 2)) := by
    linear_combination (2 * t) * ht
  have key : t * t * (A y y + 2) ≤ 0 := by linarith
  have htt : t * t ≤ 0 := by nlinarith [mul_nonneg (mul_self_nonneg t) hr0]
  have t0 : t = 0 := mul_self_eq_zero.mp (le_antisymm htt (mul_self_nonneg t))
  have hs : A x y = -(t * (A y y + 1)) := by linarith
  rw [hs, t0]
  ring

/-- Scope: abstract form of "In fact c = 0" from the singular-period subsection.
`A`, `B` are symmetric positive semidefinite bilinear forms on a real vector space,
`Q` is symmetric and nondegenerate (trivial left radical), and `A - B = c Q` as forms.
If the kernel (radical) of `A` and the kernel of `B` each contain a nonzero vector
of nonpositive `Q`-square, then `c = 0`. No radical equality is assumed; the
isotropic-implies-radical step is `radical_of_isotropic`. -/
theorem singular_normalization
    (A B Q : LinearMap.BilinForm ℝ V) (c : ℝ)
    (hAsymm : ∀ x y, A x y = A y x) (hBsymm : ∀ x y, B x y = B y x)
    (_hQsymm : ∀ x y, Q x y = Q y x)
    (hAnn : ∀ x, 0 ≤ A x x) (hBnn : ∀ x, 0 ≤ B x x)
    (hQnd : ∀ a : V, (∀ y, Q a y = 0) → a = 0)
    (hdiff : ∀ x y, A x y - B x y = c * Q x y)
    (hkerA : ∃ a : V, a ≠ 0 ∧ (∀ y, A a y = 0) ∧ Q a a ≤ 0)
    (hkerB : ∃ b : V, b ≠ 0 ∧ (∀ y, B b y = 0) ∧ Q b b ≤ 0) :
    c = 0 := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · -- c < 0: use a kernel vector of A
    exfalso
    obtain ⟨a, ha0, haK, haQ⟩ := hkerA
    have h1 := hdiff a a
    rw [haK a] at h1
    have hBa : B a a ≤ 0 := by nlinarith
    have hBa0 : B a a = 0 := le_antisymm hBa (hBnn a)
    have hrad := radical_of_isotropic B hBsymm hBnn hBa0
    apply ha0
    apply hQnd
    intro y
    have h2 := hdiff a y
    rw [haK y, hrad y] at h2
    have : c * Q a y = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (ne_of_lt hc)
    · exact h
  · exact hc
  · -- c > 0: use a kernel vector of B
    exfalso
    obtain ⟨b, hb0, hbK, hbQ⟩ := hkerB
    have h1 := hdiff b b
    rw [hbK b] at h1
    have hAb : A b b ≤ 0 := by nlinarith
    have hAb0 : A b b = 0 := le_antisymm hAb (hAnn b)
    have hrad := radical_of_isotropic A hAsymm hAnn hAb0
    apply hb0
    apply hQnd
    intro y
    have h2 := hdiff b y
    rw [hbK y, hrad y] at h2
    have : c * Q b y = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (ne_of_gt hc)
    · exact h

end MassCone

#print axioms MassCone.radical_of_isotropic
#print axioms MassCone.singular_normalization
