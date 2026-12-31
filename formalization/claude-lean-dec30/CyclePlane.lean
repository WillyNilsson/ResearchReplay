-- Module: CyclePlane
-- Formalization of the residual obstruction argument from Section 5b,
-- carried out in hyperbolic plane coordinates.
--
-- Scope and modelling choices (stated here for comparison with the manuscript):
-- * The nondegenerate quadratic plane N^⊥/N is written in an isotropic basis,
--   so the form is (x, y) ↦ x*y.
-- * The linear part of R on the plane is the matrix [[A,B],[C,D]].
-- * "Similitude of multiplier a" is the polynomial identity
--   (A x + B y)(C x + D y) = a * (x y) for all x, y.
-- * The determinant bookkeeping is taken as hypotheses:
--   det R|_{D²} = -a^12 b^4, with b² = a;
--   det R|_{D²} = (d1 * d2) * dP, where d1 is the determinant on the
--   isotropic 13-space, d2 the one on its paired quotient, and dP the one
--   on the plane;
--   d1 * d2 = a^13.
--   The underlying linear algebra (the determinants on the isotropic
--   space and its paired quotient multiply to a^13) lies outside the
--   scope of this file.  It enters only through the hypothesis `hpair`.
-- * The semilinear field action is an arbitrary ring automorphism σ.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CyclePlane

/-- Determinant specialization: dividing by the paired piece a^13 gives
the plane determinant -a. -/
theorem plane_det {K : Type*} [Field K] {a b detR d1 d2 dP : K}
    (ha : a ≠ 0) (hR : detR = -a ^ 12 * b ^ 4) (hb : b ^ 2 = a)
    (hsplit : detR = (d1 * d2) * dP) (hpair : d1 * d2 = a ^ 13) :
    dP = -a := by
  have h : a ^ 13 * (dP + a) = 0 := by
    linear_combination hR - hsplit - dP * hpair - a ^ 12 * (b ^ 2 + a) * hb
  have h13 : a ^ 13 ≠ 0 := pow_ne_zero 13 ha
  have h' : dP + a = 0 := (mul_eq_zero.mp h).resolve_left h13
  linear_combination h'

/-- A similitude of x*y with multiplier a ≠ 0 and determinant -a
interchanges the two axes, provided the characteristic is not two. -/
theorem axes {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a A B C D : K}
    (ha : a ≠ 0)
    (hmul : ∀ x y : K, (A * x + B * y) * (C * x + D * y) = a * (x * y))
    (hdet : A * D - B * C = -a) :
    A = 0 ∧ D = 0 ∧ B * C = a := by
  have hAC : A * C = 0 := by linear_combination hmul 1 0
  have hBD : B * D = 0 := by linear_combination hmul 0 1
  have hsum : A * D + B * C = a := by
    linear_combination hmul 1 1 - hAC - hBD
  have hAD2 : 2 * (A * D) = 0 := by linear_combination hsum + hdet
  have hAD : A * D = 0 := by
    rcases mul_eq_zero.mp hAD2 with h | h
    · exact absurd h h2
    · exact h
  have hBC : B * C = a := by linear_combination hsum - hAD
  have hB : B ≠ 0 := by
    intro hB
    apply ha
    rw [← hBC, hB, zero_mul]
  have hC : C ≠ 0 := by
    intro hC
    apply ha
    rw [← hBC, hC, mul_zero]
  exact ⟨(mul_eq_zero.mp hAC).resolve_right hC,
    (mul_eq_zero.mp hBD).resolve_left hB, hBC⟩

/-- An isotropic vector that is equivariant under an axis-interchanging
semilinear map vanishes. -/
theorem iso_zero {K : Type*} [Field K] (σ : K ≃+* K) {A B C D x y : K}
    (hB : B ≠ 0) (hC : C ≠ 0) (hA : A = 0) (hD : D = 0)
    (hxy : x * y = 0) (hx : σ x = A * x + B * y) (hy : σ y = C * x + D * y) :
    x = 0 ∧ y = 0 := by
  rcases mul_eq_zero.mp hxy with h | h
  · have hBy : B * y = 0 := by
      have e := hx
      rw [h, map_zero, hA] at e
      linear_combination -e
    exact ⟨h, (mul_eq_zero.mp hBy).resolve_left hB⟩
  · have hCx : C * x = 0 := by
      have e := hy
      rw [h, map_zero, hD] at e
      linear_combination -e
    exact ⟨(mul_eq_zero.mp hCx).resolve_left hC, h⟩

-- Scope of `residual_obstruction_vanishes`.  Over a field of
-- characteristic ≠ 2, let [[A,B],[C,D]] be a similitude of x*y with
-- multiplier a ≠ 0.  Assume the determinant bookkeeping hypotheses listed
-- in the header, which force the plane determinant A*D - B*C = dP to be -a.
-- Then every isotropic vector (x, y) with σ x = A x + B y and
-- σ y = C x + D y is zero, for any field automorphism σ.
/-- Residual obstruction vanishing on the quadratic plane N^⊥/N. -/
theorem residual_obstruction_vanishes {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (σ : K ≃+* K)
    {a b A B C D detR d1 d2 x y : K} (ha : a ≠ 0)
    (hmul : ∀ u v : K, (A * u + B * v) * (C * u + D * v) = a * (u * v))
    (hR : detR = -a ^ 12 * b ^ 4) (hb : b ^ 2 = a)
    (hsplit : detR = (d1 * d2) * (A * D - B * C)) (hpair : d1 * d2 = a ^ 13)
    (hxy : x * y = 0) (hx : σ x = A * x + B * y) (hy : σ y = C * x + D * y) :
    x = 0 ∧ y = 0 := by
  have hdet : A * D - B * C = -a := plane_det ha hR hb hsplit hpair
  obtain ⟨hA, hD, hBC⟩ := axes h2 ha hmul hdet
  have hB : B ≠ 0 := by
    intro hB
    apply ha
    rw [← hBC, hB, zero_mul]
  have hC : C ≠ 0 := by
    intro hC
    apply ha
    rw [← hBC, hC, mul_zero]
  exact iso_zero σ hB hC hA hD hxy hx hy

end CyclePlane

#print axioms CyclePlane.plane_det
#print axioms CyclePlane.axes
#print axioms CyclePlane.iso_zero
#print axioms CyclePlane.residual_obstruction_vanishes
