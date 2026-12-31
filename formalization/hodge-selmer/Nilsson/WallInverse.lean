module

public import Nilsson.WallDeterminant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Signs and the distinguished inverse column of the wall matrix. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall
open Matrix Finset

theorem volume_pos (m k n : ℕ) : 0 < volume m k n := by
  apply prod_pos
  intro i _
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))

theorem det_ne_zero (m k n : ℕ) (h : k+n ≤ m+1) : (M m k n).det ≠ 0 := by
  rw [det m k n h]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (volume_pos _ _ _).ne'

theorem last_cofactor (m k r : ℕ) :
    (M m k (r+1)).adjugate (Fin.last r) (Fin.last r) = (M m k r).det := by
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last,Fin.val_last,← two_mul,
    pow_mul,neg_one_sq,one_pow,one_mul]
  rfl

def column (m k r : ℕ) (i : Fin (r+1)) := (M m k (r+1))⁻¹ i (Fin.last r)

theorem last_entry (m k r : ℕ) (h : k+r ≤ m) :
    (-1:ℚ)^r * column m k r (Fin.last r) = volume m k r / volume m k (r+1) := by
  rw [column,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,last_cofactor,
    det m k (r+1) (by omega),det m k r (by omega),Nat.choose_succ_succ' r 1,
    Nat.choose_one_right,pow_add]
  have hv := volume_pos m k (r+1)
  field_simp

theorem signed_positive (m k r : ℕ) (h : k+r ≤ m) :
    0 < (-1:ℚ)^r * (M m k (r+1))⁻¹ (Fin.last r) (Fin.last r) :=
  by change 0 < (-1:ℚ)^r * column m k r (Fin.last r)
     rw [last_entry m k r h]
     exact div_pos (volume_pos _ _ _) (volume_pos _ _ _)

theorem column_eq (m k r : ℕ) (h : k+r ≤ m) (i : Fin (r+1)) :
    (∑ j, (m.choose (k+i.val+j.val) : ℚ) * column m k r j) =
      if i = Fin.last r then 1 else 0 := by
  change (M m k (r+1) * (M m k (r+1))⁻¹) i (Fin.last r) = _
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne_zero _ _ _ (by omega))),Matrix.one_apply]

end Nilsson.Wall
