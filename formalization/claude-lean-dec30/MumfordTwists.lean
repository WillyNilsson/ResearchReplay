import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# MumfordTwists

Pure braid computation of the draft (Section 5, "Pure braid computation"):
the half-twist matrices `A₁, A₂`, the full twists `a = q⁻¹ A₁²`, `b = q⁻¹ A₂²`,
their determinants and traces, and the cubic relation `x^3 - 3x + 1 = 0`
for `x = q + q⁻¹` when `q^6 + q^3 + 1 = 0`. We also show `d = x² - 4` and
`Δ = 3x² - x³ - 4 = 3(x² - x - 1)` are nonzero (characteristic zero).
-/

namespace MumfordTwists

open Matrix

variable {F : Type*} [Field F]

/-- Half twist matrix `A₁`. -/
def A₁ (q : F) : Matrix (Fin 2) (Fin 2) F := !![-q, 0; 1, 1]

/-- Half twist matrix `A₂`. -/
def A₂ (q : F) : Matrix (Fin 2) (Fin 2) F := !![1, q; 0, -q]

/-- Full twist `a = q⁻¹ A₁²`. -/
def a (q : F) : Matrix (Fin 2) (Fin 2) F := q⁻¹ • (A₁ q) ^ 2

/-- Full twist `b = q⁻¹ A₂²`. -/
def b (q : F) : Matrix (Fin 2) (Fin 2) F := q⁻¹ • (A₂ q) ^ 2

lemma a_eq {q : F} (hq : q ≠ 0) : a q = !![q, 0; q⁻¹ - 1, q⁻¹] := by
  have hp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, A₁, sq, Matrix.mul_apply, Fin.sum_univ_two, hq]
  all_goals first
    | ring1
    | linear_combination hp
    | linear_combination (-1 : F) * hp
    | linear_combination q * hp
    | linear_combination (-q) * hp
    | linear_combination (1 - q) * hp
    | linear_combination (q - 1) * hp

lemma b_eq {q : F} (hq : q ≠ 0) : b q = !![q⁻¹, 1 - q; 0, q] := by
  have hp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [b, A₂, sq, Matrix.mul_apply, Fin.sum_univ_two, hq]
  all_goals first
    | ring1
    | linear_combination hp
    | linear_combination (-1 : F) * hp
    | linear_combination q * hp
    | linear_combination (-q) * hp
    | linear_combination (1 - q) * hp
    | linear_combination (q - 1) * hp

theorem det_a {q : F} (hq : q ≠ 0) : (a q).det = 1 := by
  have hp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  rw [a_eq hq, Matrix.det_fin_two_of]
  linear_combination hp

theorem det_b {q : F} (hq : q ≠ 0) : (b q).det = 1 := by
  have hp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  rw [b_eq hq, Matrix.det_fin_two_of]
  linear_combination hp

theorem det_ab {q : F} (hq : q ≠ 0) : (a q * b q).det = 1 := by
  simp [Matrix.det_mul, det_a hq, det_b hq]

theorem trace_a {q : F} (hq : q ≠ 0) : (a q).trace = q + q⁻¹ := by
  rw [a_eq hq, Matrix.trace_fin_two_of]

theorem trace_b {q : F} (hq : q ≠ 0) : (b q).trace = q + q⁻¹ := by
  rw [b_eq hq, Matrix.trace_fin_two_of, add_comm]

theorem trace_ab {q : F} (hq : q ≠ 0) : (a q * b q).trace = q + q⁻¹ := by
  have hp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  rw [a_eq hq, b_eq hq, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  linear_combination hp

/-- The cubic relation for `x = q + q⁻¹`. -/
theorem cubic {q : F} (hq : q ≠ 0) (h : q ^ 6 + q ^ 3 + 1 = 0) :
    (q + q⁻¹) ^ 3 - 3 * (q + q⁻¹) + 1 = 0 := by
  have hp : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have hx : q * (q + q⁻¹) = q ^ 2 + 1 := by linear_combination hp
  have hm : q ^ 3 * ((q + q⁻¹) ^ 3 - 3 * (q + q⁻¹) + 1) = 0 := by
    linear_combination h + ((q * (q + q⁻¹)) ^ 2 + (q * (q + q⁻¹)) * (q ^ 2 + 1)
      + (q ^ 2 + 1) ^ 2 - 3 * q ^ 2) * hx
  exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero 3 hq)

/-- `d = x² - 4` is nonzero (characteristic zero). -/
theorem d_ne_zero [CharZero F] {q : F} (hq : q ≠ 0) (h : q ^ 6 + q ^ 3 + 1 = 0) :
    (q + q⁻¹) ^ 2 - 4 ≠ 0 := by
  have hc := cubic hq h
  generalize q + q⁻¹ = x at hc ⊢
  intro hd
  have hx1 : x = -1 := by linear_combination hc - x * hd
  rw [hx1] at hd
  norm_num at hd

/-- `Δ = 3x² - x³ - 4 = 3(x² - x - 1)`. -/
theorem Delta_eq {q : F} (hq : q ≠ 0) (h : q ^ 6 + q ^ 3 + 1 = 0) :
    3 * (q + q⁻¹) ^ 2 - (q + q⁻¹) ^ 3 - 4 = 3 * ((q + q⁻¹) ^ 2 - (q + q⁻¹) - 1) := by
  have hc := cubic hq h
  linear_combination (-1 : F) * hc

/-- `Δ = 3x² - x³ - 4` is nonzero (characteristic zero). -/
theorem Delta_ne_zero [CharZero F] {q : F} (hq : q ≠ 0) (h : q ^ 6 + q ^ 3 + 1 = 0) :
    3 * (q + q⁻¹) ^ 2 - (q + q⁻¹) ^ 3 - 4 ≠ 0 := by
  have hc := cubic hq h
  generalize q + q⁻¹ = x at hc ⊢
  intro hD
  have E3 : (3 : F) * (x ^ 2 - x - 1) = 0 := by linear_combination hD + hc
  have h3 : (3 : F) ≠ 0 := by norm_num
  have e : x ^ 2 - x - 1 = 0 := (mul_eq_zero.mp E3).resolve_left h3
  have hx2 : x = 2 := by linear_combination (x + 1) * e - hc
  rw [hx2] at e
  norm_num at e

/-- Main summary: for `q ≠ 0` with `q^6+q^3+1=0` in a field of characteristic zero,
`det a = det b = det(ab) = 1`, `tr a = tr b = tr(ab) = x = q + q⁻¹`,
`x^3 - 3x + 1 = 0`, and `d = x²-4`, `Δ = 3x²-x³-4` are nonzero. -/
theorem main [CharZero F] {q : F} (hq : q ≠ 0) (h : q ^ 6 + q ^ 3 + 1 = 0) :
    (a q).det = 1 ∧ (b q).det = 1 ∧ (a q * b q).det = 1 ∧
    (a q).trace = q + q⁻¹ ∧ (b q).trace = q + q⁻¹ ∧ (a q * b q).trace = q + q⁻¹ ∧
    (q + q⁻¹) ^ 3 - 3 * (q + q⁻¹) + 1 = 0 ∧
    (q + q⁻¹) ^ 2 - 4 ≠ 0 ∧
    3 * (q + q⁻¹) ^ 2 - (q + q⁻¹) ^ 3 - 4 ≠ 0 :=
  ⟨det_a hq, det_b hq, det_ab hq, trace_a hq, trace_b hq, trace_ab hq,
    cubic hq h, d_ne_zero hq h, Delta_ne_zero hq h⟩

end MumfordTwists

#print axioms MumfordTwists.main
#print axioms MumfordTwists.cubic
#print axioms MumfordTwists.trace_ab
#print axioms MumfordTwists.Delta_eq
