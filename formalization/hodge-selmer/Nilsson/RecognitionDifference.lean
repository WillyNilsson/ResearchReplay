module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! If x has nilpotence index m+1, the difference of two independent
copies has nonzero 2m-th power over a field of characteristic zero. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module
open scoped TensorProduct

variable {K A B J : Type*} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]

theorem square_tmul {x : A} (h : x ⊗ₜ[K] x = 0) : x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  let b := l.smulRight l
  have hh := congrArg (TensorProduct.lift b) h
  rw [TensorProduct.lift.tmul,map_zero] at hh
  exact mul_self_eq_zero.mp hh

theorem middle {x y : A} {m : ℕ} (hx : x^(m+1) = 0) (hy : y^(m+1) = 0) :
    (x+y)^(2*m) = x^m * y^m * ↑((2*m).choose m) := by
  rw [add_pow,Finset.sum_eq_single m]
  · rw [show 2*m-m=m by omega]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with e | e
    · have h : y^(2*m-j) = 0 := pow_eq_zero_of_le (by omega) hy
      rw [h,mul_zero,zero_mul]
    · have h : x^j = 0 := pow_eq_zero_of_le (by omega) hx
      rw [h,zero_mul,zero_mul]
  · intro hm
    exact (hm (Finset.mem_range.mpr (by omega))).elim

variable (K) [CharZero K]

theorem difference {x : A} {m : ℕ} (hm : 0 < m) (hx : x^(m+1) = 0)
    (h : (x ⊗ₜ[K] (1:A) - (1:A) ⊗ₜ[K] x)^(m+1) = 0) : x^m = 0 := by
  have hh := pow_eq_zero_of_le (show m+1 ≤ 2*m by omega) h
  rw [sub_eq_add_neg,middle] at hh
  · rw [neg_pow,Algebra.TensorProduct.tmul_pow,Algebra.TensorProduct.tmul_pow,one_pow,
      mul_left_comm,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at hh
    have hu : IsUnit (((2*m).choose m : ℕ) : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    have hv := hu.map (algebraMap K (A ⊗[K] A))
    rw [map_natCast] at hv
    exact square_tmul (K:=K) (((isUnit_neg_one.pow m).mul_right_eq_zero).mp
      (hv.mul_left_eq_zero.mp hh))
  · rw [Algebra.TensorProduct.tmul_pow,hx,TensorProduct.zero_tmul]
  · rw [neg_pow,Algebra.TensorProduct.tmul_pow,hx,TensorProduct.tmul_zero,mul_zero]

end Nilsson.Recognition

