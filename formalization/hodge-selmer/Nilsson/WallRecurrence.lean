module

public import Nilsson.WallEliminate
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Ring

/-! A one-step recursion for all leading binomial minors. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall
open Matrix Finset

def rows (k n : ℕ) (i : Fin n) : ℚ := ((k:ℚ)+i.val+1)⁻¹
def cols (n : ℕ) (j : Fin n) : ℚ := -((j.val:ℚ)+1)

theorem subblock (m k n : ℕ) :
    (reduce m k n * M m k (n+1)).submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j => rows k n i * (Matrix.of
        (fun i j => cols n j * M (m+1) (k+2) n i j)) i j) := by
  ext i j
  rw [submatrix_apply,reduced_row,of_apply,of_apply,rows,cols,M,of_apply,Fin.val_succ,
    Nat.cast_add,Nat.cast_one,show k + i.val + 1 + (j.val+1) = k+2+i.val+j.val by omega,
    div_eq_mul_inv]
  ac_rfl

theorem recurrence (m k n : ℕ) :
    (M m k (n+1)).det = (m.choose k : ℚ) *
      ((∏ i, rows k n i) * ((∏ i, cols n i) * (M (m+1) (k+2) n).det)) := by
  let A := reduce m k n * M m k (n+1)
  have he : A.det = (M m k (n+1)).det := by
    unfold A
    rw [det_mul,reduce_det,one_mul]
  have h0 : A 0 0 = m.choose k := reduced_zero m k n 0
  have hz : ∀ i : Fin n, A i.succ 0 = 0 := by
    intro i
    dsimp only [A]
    rw [reduced_row]
    simp
  rw [← he,det_succ_column_zero,Fin.sum_univ_succ]
  simp only [hz,mul_zero,zero_mul,sum_const_zero,add_zero,h0,Fin.val_zero,pow_zero,one_mul,
    Fin.succAbove_zero]
  dsimp only [A]
  rw [subblock,det_mul_column,det_mul_row]

theorem cols_prod (n : ℕ) :
    (∏ i, cols n i) = (-1:ℚ)^n * n.factorial := by
  unfold cols
  rw [Finset.prod_neg,Finset.card_univ,Fintype.card_fin,Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
  rw [← Fin.prod_univ_eq_prod_range]
  simp

theorem rows_prod (k n : ℕ) :
    (∏ i, rows k n i) = (k.factorial:ℚ)/(k+n).factorial := by
  induction n with
  | zero => simp [Nat.factorial_ne_zero]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ i, rows k n i) * ((k:ℚ)+n+1)⁻¹ = _
    rw [ih,Nat.add_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_add,div_eq_mul_inv,div_eq_mul_inv,_root_.mul_inv_rev, mul_assoc]

theorem det_step (m k n : ℕ) :
    (M m k (n+1)).det = (-1:ℚ)^n *
      ((m.choose k : ℚ) * k.factorial * n.factorial / (k+n).factorial) *
        (M (m+1) (k+2) n).det := by
  rw [recurrence,rows_prod,cols_prod,div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

end Nilsson.Wall
