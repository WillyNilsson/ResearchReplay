module

public import Nilsson.ConeGlobal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite low-frequency estimate, conditional only on the numerical
packing and conductor inequalities supplied by the lattice geometry. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical

variable {J P : Type*} [Fintype J] [Fintype P]
  {k : J → Type*} [∀ j, Field (k j)] [∀ j, Fintype (k j)]
  {l : P → Type*} [∀ p, Field (l p)] [∀ p, Fintype (l p)]
  (A : ∀ p, Bit.FourMat (l p))
  (odd : ∀ j, (2 : k j) ≠ 0)
  {I : Type*} [Fintype I] (χ : I → AddChar (Coeffs k × Coeffs l) ℂ)
  (w : I → ℂ) (W : ℝ) (hw : ∀ i, ‖w i‖ ≤ W)

include odd hw

theorem finite_sum (d : ℝ) (hd : 0 ≤ d)
    (large : ∀ i, d ≤ (conductor (component (onModulus (χ i))) : ℝ)) :
    d * (modulus k : ℝ)^6 * ‖∑ i, w i * normalized (χ i) A‖ ≤
      (Fintype.card I : ℝ) * (W * (Bit.matrixMass A : ℝ)) := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  have hs (i : I) :
      d * (modulus k : ℝ)^6 * ‖w i * normalized (χ i) A‖ ≤ W * (Bit.matrixMass A : ℝ) := by
    have hc := conductor_bound (χ i) A odd
    have h := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (large i) (by positivity))
      (norm_nonneg _)).trans hc
    rw [norm_mul,mul_left_comm]
    exact mul_le_mul (hw i) h (by positivity) ((norm_nonneg _).trans (hw i))
  have hh := sum_le_sum (s := univ) (fun i _ => hs i)
  rwa [sum_const,card_univ,nsmul_eq_mul] at hh

theorem packed_sum (Y c C : ℝ) (hy : 0 < Y) (hc : 0 ≤ c) (hW : 0 ≤ W)
    (count : (Fintype.card I : ℝ) ≤ C*Y^30)
    (large : ∀ i, c*Y^197 ≤ (conductor (component (onModulus (χ i))) : ℝ)) :
    c * Y^167 * (modulus k : ℝ)^6 * ‖∑ i, w i * normalized (χ i) A‖ ≤
      C * W * (Bit.matrixMass A : ℝ) := by
  have hp : 0 ≤ (Bit.matrixMass A : ℝ) := by rw [fixed_mass]; positivity
  have he := (finite_sum A odd χ w W hw (c*Y^197) (by positivity) large).trans
    (mul_le_mul_of_nonneg_right count (mul_nonneg hW hp))
  apply le_of_mul_le_mul_left _ (pow_pos hy 30)
  convert he using 1 <;> ring

end Nilsson.Cone
end
