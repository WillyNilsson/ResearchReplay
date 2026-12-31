module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A determinant-preserving row difference for the wall matrix.
The binomial identity holds across the zero entries as well. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall
open Matrix Finset

def M (m k n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  of fun i j => m.choose (k+i.val+j.val)

def ratio (m l : ℕ) : ℚ := ((m:ℚ)+1)/(l+1)-1

theorem entry (m l j : ℕ) :
    (m.choose (l+1+j) : ℚ) - ratio m l * m.choose (l+j) =
      -(j:ℚ) / (l+1) * (m+1).choose (l+1+j) := by
  have hp := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_succ' m (l+j))
  have hm := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq m (l+j))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hp hm
  rw [show l+1+j = l+j+1 by omega,ratio]
  field_simp
  linear_combination ((l:ℚ)+1) * (-hp) - hm

/-- A lower bidiagonal matrix, with subtraction from the preceding row. -/
def reduce (m k n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  of (Fin.cases (fun j => if 0 = j then 1 else 0)
    (fun i j => (if i.succ = j then 1 else 0) -
      (if i.castSucc = j then ratio m (k+i.val) else 0)))

theorem reduce_lower (m k n : ℕ) : (reduce m k n).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  cases i using Fin.cases with
  | zero => simp [reduce,ne_of_lt hij]
  | succ i =>
    have h : i.castSucc ≠ j := ne_of_lt (i.castSucc_lt_succ.trans hij)
    simp [reduce,ne_of_lt hij,h]

theorem reduce_det (m k n : ℕ) : (reduce m k n).det = 1 := by
  rw [det_of_isLowerTriangular _ (reduce_lower m k n)]
  apply prod_eq_one
  intro i _
  cases i using Fin.cases with
  | zero => simp [reduce]
  | succ i =>
    have h : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
    simp [reduce,h]

theorem reduced_zero (m k n : ℕ) (j : Fin (n+1)) :
    (reduce m k n * M m k (n+1)) 0 j = m.choose (k+j.val) := by
  simp [Matrix.mul_apply,reduce,M,ite_mul]

theorem reduced_row (m k n : ℕ) (i : Fin n) (j : Fin (n+1)) :
    (reduce m k n * M m k (n+1)) i.succ j =
      -(j.val:ℚ) / (k+i.val+1) * (m+1).choose (k+i.val+1+j.val) := by
  simp only [Matrix.mul_apply,reduce,of_apply,Fin.cases_succ,sub_mul,ite_mul,zero_mul,one_mul,
    sum_sub_distrib]
  simpa [M,Nat.add_assoc] using entry m (k+i.val) j.val

end Nilsson.Wall
