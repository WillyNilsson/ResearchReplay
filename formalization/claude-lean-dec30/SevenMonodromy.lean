import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# SevenMonodromy

This file covers the purely algebraic part of the cocycle and full-twist computation.
It does not formalize the topology of the punctured line, the braid action, or
the deck factors.

* A rank-one cocycle is a map `c : G → K` with `c (g*h) = c g + χ g * c h`.
  For it we prove `c (u v u⁻¹) = (1 - χ v) c u + χ u c v`.
  The normalized entries `z = c/(1-χ)` then transform by the half-twist
  `(z_u, z_v) ↦ ((1-q_u) z_u + q_u z_v, z_u)`.
* Two successive half-twists with free scalar inputs act on the adjacent
  differences `(z₁ - z₂, z₂ - z₃)` by the matrices `A` and `B`.
* We compute the traces and determinants of `A` and `B`, and `Tr(AB)`.
-/

namespace SevenMonodromy

section Cocycle

variable {G : Type*} [Group G] {K : Type*} [Field K]
variable (χ : G →* K) (c : G → K)

lemma cocycle_one (hc : ∀ g h, c (g * h) = c g + χ g * c h) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, map_one, one_mul] at h
  linear_combination -h

lemma cocycle_inv (hc : ∀ g h, c (g * h) = c g + χ g * c h) (u : G) :
    χ u * c u⁻¹ = - c u := by
  have h := hc u u⁻¹
  rw [mul_inv_cancel, cocycle_one χ c hc] at h
  linear_combination -h

lemma char_conj (u v : G) : χ (u * v * u⁻¹) = χ v := by
  have hu : χ u * χ u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [map_mul, map_mul]
  linear_combination χ v * hu

/-- Cocycle value on the conjugated generator `u v u⁻¹`. -/
theorem cocycle_conj (hc : ∀ g h, c (g * h) = c g + χ g * c h) (u v : G) :
    c (u * v * u⁻¹) = (1 - χ v) * c u + χ u * c v := by
  have h := cocycle_inv χ c hc u
  rw [hc (u * v) u⁻¹, hc u v, map_mul]
  linear_combination χ v * h

end Cocycle

/-- Half-twist on normalized entries. Here `p` is the character of the first
element of the pair. -/
def halfTwist {R : Type*} [CommRing R] (p x y : R) : R × R :=
  ((1 - p) * x + p * y, x)

/- Scope: the half twist `(u,v) ↦ (u v u⁻¹, u)` exchanges the characters.
It transforms the normalized cocycle entries `z = c/(1-χ)` by `halfTwist`.
We assume both characters differ from 1. -/
theorem normalized_halfTwist {G : Type*} [Group G] {K : Type*} [Field K]
    (χ : G →* K) (c : G → K) (hc : ∀ g h, c (g * h) = c g + χ g * c h)
    (u v : G) (hu : 1 - χ u ≠ 0) (hv : 1 - χ v ≠ 0) :
    χ (u * v * u⁻¹) = χ v ∧
    (c (u * v * u⁻¹) / (1 - χ (u * v * u⁻¹)), c u / (1 - χ u))
      = halfTwist (χ u) (c u / (1 - χ u)) (c v / (1 - χ v)) := by
  refine ⟨char_conj χ u v, ?_⟩
  rw [char_conj, cocycle_conj χ c hc]
  unfold halfTwist
  refine Prod.ext ?_ rfl
  dsimp only
  have e1 : (1 - χ u) * (c u / (1 - χ u)) = c u := by field_simp
  have e2 : (1 - χ v) * c u / (1 - χ v) = c u := by field_simp
  rw [e1, add_div, e2, mul_div_assoc]

section Matrices

variable {R : Type*} [CommRing R]

/-- Full twist on the pair (1,2): two half-twists, characters (q₁,q₂) then (q₂,q₁). -/
def twist12 (q1 q2 : R) (z : Fin 3 → R) : Fin 3 → R :=
  let w := halfTwist q1 (z 0) (z 1)
  let w' := halfTwist q2 w.1 w.2
  ![w'.1, w'.2, z 2]

/-- Full twist on the pair (2,3): two half-twists, characters (q₂,q₃) then (q₃,q₂). -/
def twist23 (q2 q3 : R) (z : Fin 3 → R) : Fin 3 → R :=
  let w := halfTwist q2 (z 1) (z 2)
  let w' := halfTwist q3 w.1 w.2
  ![z 0, w'.1, w'.2]

/-- Adjacent differences. -/
def diffs (z : Fin 3 → R) : Fin 2 → R := ![z 0 - z 1, z 1 - z 2]

def matA (q1 q2 : R) : Matrix (Fin 2) (Fin 2) R := !![q1 * q2, 0; 1 - q1, 1]

def matB (q2 q3 : R) : Matrix (Fin 2) (Fin 2) R := !![1, q2 * (1 - q3); 0, q2 * q3]

/- Scope: the full twist on (1,2) acts on the difference basis by `A`. -/
theorem twist12_diffs (q1 q2 : R) (z : Fin 3 → R) (i : Fin 2) :
    diffs (twist12 q1 q2 z) i = ∑ j, matA q1 q2 i j * diffs z j := by
  fin_cases i <;> simp [Fin.sum_univ_two, twist12, halfTwist, diffs, matA] <;> ring

/- Scope: the full twist on (2,3) acts on the difference basis by `B`. -/
theorem twist23_diffs (q2 q3 : R) (z : Fin 3 → R) (i : Fin 2) :
    diffs (twist23 q2 q3 z) i = ∑ j, matB q2 q3 i j * diffs z j := by
  fin_cases i <;> simp [Fin.sum_univ_two, twist23, halfTwist, diffs, matB] <;> ring

theorem trace_A (q1 q2 : R) : (matA q1 q2).trace = q1 * q2 + 1 := by
  unfold matA
  rw [Matrix.trace_fin_two_of]

theorem det_A (q1 q2 : R) : (matA q1 q2).det = q1 * q2 := by
  unfold matA
  rw [Matrix.det_fin_two_of]
  ring

theorem trace_B (q2 q3 : R) : (matB q2 q3).trace = 1 + q2 * q3 := by
  unfold matB
  rw [Matrix.trace_fin_two_of]

theorem det_B (q2 q3 : R) : (matB q2 q3).det = q2 * q3 := by
  unfold matB
  rw [Matrix.det_fin_two_of]
  ring

/- Scope: Tr(AB) = q₂(1 + q₁q₃) over any commutative ring. -/
theorem trace_AB (q1 q2 q3 : R) :
    (matA q1 q2 * matB q2 q3).trace = q2 * (1 + q1 * q3) := by
  unfold matA matB
  rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  ring

end Matrices

end SevenMonodromy

#print axioms SevenMonodromy.cocycle_conj
#print axioms SevenMonodromy.normalized_halfTwist
#print axioms SevenMonodromy.twist12_diffs
#print axioms SevenMonodromy.twist23_diffs
#print axioms SevenMonodromy.trace_A
#print axioms SevenMonodromy.det_A
#print axioms SevenMonodromy.trace_B
#print axioms SevenMonodromy.det_B
#print axioms SevenMonodromy.trace_AB
