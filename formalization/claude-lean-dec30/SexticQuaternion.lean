import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Binary quaternion matrices over a field with involution

`K` is a field with an involution `star` (a `StarRing` structure; the field is
commutative, so `star` is a ring automorphism of order ≤ 2).  Fix `d : K` with
`star d = d`.  We study
  `Q d a b = [[a, -d * star b], [b, star a]]`
and the diagonal form `J d = diag(1, d)`.

The hypothesis `d ≠ 0` from the manuscript is not needed for any of the
identities below, so it is omitted (the results hold a fortiori).
-/

namespace SexticQuaternion

open Matrix

variable {K : Type*} [Field K] [StarRing K]

/-- The diagonal Hermitian form `diag(1, d)`. -/
def J (d : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, d]

/-- The quaternion matrix with first row `(a, -d * star b)` and second row `(b, star a)`. -/
def Q (d a b : K) : Matrix (Fin 2) (Fin 2) K := !![a, -d * star b; b, star a]

/-- Product formula: the set of matrices `Q d a b` is closed under multiplication. -/
theorem Q_mul {d : K} (hd : star d = d) (a b c e : K) :
    Q d a b * Q d c e = Q d (a * c - d * star b * e) (b * c + star a * e) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hd] <;> ring

/-- Determinant (reduced norm) formula. -/
theorem Q_det (d a b : K) :
    (Q d a b).det = a * star a + d * b * star b := by
  rw [Q, Matrix.det_fin_two_of]
  ring

/-- The form identity `Qᴴ diag(1,d) Q = (a ā + d b b̄) • diag(1,d)`. -/
theorem Q_form' {d : K} (hd : star d = d) (a b : K) :
    (Q d a b)ᴴ * J d * Q d a b = (a * star a + d * b * star b) • J d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hd] <;> ring

/-- The form identity `Qᴴ diag(1,d) Q = det(Q) • diag(1,d)`. -/
theorem Q_form {d : K} (hd : star d = d) (a b : K) :
    (Q d a b)ᴴ * J d * Q d a b = (Q d a b).det • J d := by
  rw [Q_det]
  exact Q_form' hd a b

/-- Converse: a 2×2 matrix preserving the form `diag(1,d)` with determinant 1
has the quaternion shape `Q d a b` (with `a = M 0 0`, `b = M 1 0`). -/
theorem eq_Q_of_preserves {d : K} (M : Matrix (Fin 2) (Fin 2) K)
    (hM : Mᴴ * J d * M = J d) (hdet : M.det = 1) :
    M = Q d (M 0 0) (M 1 0) := by
  rw [Matrix.det_fin_two] at hdet
  have e00 : star (M 0 0) * M 0 0 + d * star (M 1 0) * M 1 0 = 1 := by
    have h := congrFun (congrFun hM 0) 0
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h
    linear_combination h
  have e01 : star (M 0 0) * M 0 1 + d * star (M 1 0) * M 1 1 = 0 := by
    have h := congrFun (congrFun hM 0) 1
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h
    linear_combination h
  have hs : M 1 1 = star (M 0 0) := by
    linear_combination (-(M 1 1)) * e00 + (M 1 0) * e01 + star (M 0 0) * hdet
  have hq : M 0 1 = -d * star (M 1 0) := by
    linear_combination (-(M 0 1)) * e00 + (M 0 0) * e01 + (-(d * star (M 1 0))) * hdet
  conv_lhs => rw [Matrix.eta_fin_two M]
  rw [hs, hq, Q]

/-- Combined converse: form-preserving determinant-one matrices are exactly
norm-one quaternion matrices. -/
theorem preserves_iff {d : K} (hd : star d = d) (M : Matrix (Fin 2) (Fin 2) K) :
    (Mᴴ * J d * M = J d ∧ M.det = 1) ↔
      ∃ a b : K, M = Q d a b ∧ a * star a + d * b * star b = 1 := by
  constructor
  · rintro ⟨hM, hdet⟩
    refine ⟨M 0 0, M 1 0, eq_Q_of_preserves M hM hdet, ?_⟩
    have h := eq_Q_of_preserves M hM hdet
    rw [← Q_det, ← h]
    exact hdet
  · rintro ⟨a, b, rfl, hn⟩
    refine ⟨?_, ?_⟩
    · rw [Q_form' hd, hn, one_smul]
    · rw [Q_det]
      exact hn

end SexticQuaternion

-- Scope: product formula for quaternion matrices Q(a,b).
#print axioms SexticQuaternion.Q_mul
-- Scope: determinant a ā + d b b̄.
#print axioms SexticQuaternion.Q_det
-- Scope: Qᴴ diag(1,d) Q = det(Q) • diag(1,d).
#print axioms SexticQuaternion.Q_form
-- Scope: converse, form-preserving det-1 matrices have shape Q(a,b).
#print axioms SexticQuaternion.eq_Q_of_preserves
-- Scope: characterization SU(diag(1,d)) = norm-one quaternion matrices.
#print axioms SexticQuaternion.preserves_iff
