module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Choose.Sum

/-! The two extreme strings on the square X × X. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap Finset

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    {L R : End k E} {d : ℕ} {u : E}

theorem kill_more {n : ℕ} (h : (L^(d+1)) u = 0) (hn : d < n) :
    (L^n) u = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_add,mul_apply_eq_comp,h,map_zero]

theorem square_top (c : Commute L R) (hL : (L^(d+1)) u = 0) (hR : (R^(d+1)) u = 0) :
    (L+R) ((L^d * R^d) u) = 0 := by
  rw [LinearMap.add_apply,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← mul_assoc,← pow_succ',((c.pow_left d).pow_right d).eq,← mul_assoc,← pow_succ',
    ((c.pow_left (d+1)).pow_right d).eq,← ((c.pow_left d).pow_right (d+1)).eq,
    mul_apply_eq_comp,mul_apply_eq_comp,hL,hR,map_zero,map_zero,add_zero]

theorem square_power (c : Commute L R) (hL : (L^(d+1)) u = 0) (hR : (R^(d+1)) u = 0) :
    ((L+R)^(2*d)) u = ((2*d).choose d : k) • ((L^d * R^d) u) := by
  rw [c.add_pow,LinearMap.sum_apply,sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · rw [show 2*d-d = d by omega,← Nat.cast_comm,← nsmul_eq_mul,Nat.cast_smul_eq_nsmul]
    exact LinearMap.smul_apply _ _ _
  intro i _ h
  have he : (L^i * R^(2*d-i)) u = 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [mul_apply_eq_comp,kill_more hR (by omega),map_zero]
    rw [((c.pow_left i).pow_right (2*d-i)).eq,mul_apply_eq_comp,kill_more hL h,map_zero]
  rw [← Nat.cast_comm,← nsmul_eq_mul,LinearMap.smul_apply,he,smul_zero]

end Nilsson.CycleRank
