import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ArtinSchreierPole

open Polynomial

/-- Scope: over any field `K` and any polynomial `P` of odd degree, there are no
polynomials `A, B` with `B ≠ 0` and `A^2 + A*B = P*B^2`. This is the cross-multiplied
form of "no rational function `g = A/B` satisfies `g^2 + g = P`".
Proof: compare natural degrees. If `deg A > deg B` the left side has even degree `2 deg A`.
Otherwise it has degree at most `2 deg B`, which is less than `deg P + 2 deg B`.
The right side always has the odd degree `deg P + 2 deg B`. -/
theorem no_AS_solution {K : Type*} [Field K] (P : K[X]) (hP : Odd P.natDegree)
    (A B : K[X]) (hB : B ≠ 0) : A ^ 2 + A * B ≠ P * B ^ 2 := by
  intro h
  obtain ⟨k, hk⟩ := hP
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hk
    omega
  have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
  have hR : (P * B ^ 2).natDegree = P.natDegree + 2 * B.natDegree := by
    rw [natDegree_mul hP0 hB2, natDegree_pow]
  have hfac : A ^ 2 + A * B = A * (A + B) := by ring
  rw [hfac] at h
  by_cases hAB : B.natDegree < A.natDegree
  · have hA0 : A ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hAB
      omega
    have hsum : (A + B).natDegree = A.natDegree :=
      natDegree_add_eq_left_of_natDegree_lt hAB
    have hS0 : A + B ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hsum
      omega
    have hL : (A * (A + B)).natDegree = A.natDegree + A.natDegree := by
      rw [natDegree_mul hA0 hS0, hsum]
    rw [h, hR] at hL
    omega
  · have h1 : (A * (A + B)).natDegree ≤ A.natDegree + (A + B).natDegree :=
      natDegree_mul_le
    have h2 : (A + B).natDegree ≤ max A.natDegree B.natDegree := natDegree_add_le A B
    rw [h, hR] at h1
    have hmax : max A.natDegree B.natDegree = B.natDegree := max_eq_right (by omega)
    rw [hmax] at h2
    omega

/-- The specific polynomial `(X + c)(X^4 + X + d)` has exact degree five over any field. -/
theorem degree_five {K : Type*} [Field K] (c d : K) :
    ((X + C c) * (X ^ 4 + X + C d)).natDegree = 5 := by
  have h4 : (X ^ 4 + X + C d : K[X]).natDegree = 4 := by
    rw [natDegree_add_C]
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [natDegree_X_pow, natDegree_X]
  have hq0 : (X ^ 4 + X + C d : K[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at h4
    omega
  rw [natDegree_mul (X_add_C_ne_zero c) hq0, natDegree_X_add_C, h4]

/-- Scope: specialization to `P = (X + c)(X^4 + X + d)` over a field of characteristic two.
The characteristic hypothesis `(2 : K) = 0` is recorded but not needed by the argument.
For all `A, B` with `B ≠ 0`, `A^2 + A*B ≠ P*B^2`. -/
theorem no_AS_solution_char_two {K : Type*} [Field K] (_hchar : (2 : K) = 0) (c d : K)
    (A B : K[X]) (hB : B ≠ 0) :
    A ^ 2 + A * B ≠ ((X + C c) * (X ^ 4 + X + C d)) * B ^ 2 :=
  no_AS_solution _ (by rw [degree_five]; exact ⟨2, by norm_num⟩) A B hB

end ArtinSchreierPole

#print axioms ArtinSchreierPole.no_AS_solution
#print axioms ArtinSchreierPole.degree_five
#print axioms ArtinSchreierPole.no_AS_solution_char_two
