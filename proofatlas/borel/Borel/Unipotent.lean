import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Explicit factorization at a principal congruence cell. No characteristic
restriction or choice of a square root is needed. The valuation argument
placing the three parameters in the ideal is separate. -/
namespace SmallCell
open Matrix
variable {K : Type*} [Field K]

def upper (x : K) : Matrix (Fin 2) (Fin 2) K := !![1, x; 0, 1]
def lower (x : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; x, 1]

theorem factor (a b c d : K) (det : a*d - b*c = 1) (hd : d ≠ 0) (hs : c+d ≠ 0) :
    let v := c+d-1
    let w := (d-1)/(c+d)
    let u := (b-w)/d
    !![a, b; c, d] = upper u * lower v * lower 1 * upper w * lower (-1) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  all_goals try ring1
  all_goals linear_combination (c+d)^2 * det

end SmallCell
#print axioms SmallCell.factor
