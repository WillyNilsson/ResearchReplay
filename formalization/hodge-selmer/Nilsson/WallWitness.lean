module

public import Nilsson.WallTests
public import Nilsson.WallColumn
import Mathlib.Tactic.Ring

/-! A concrete nonzero vector annihilating the entire complementary space. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall.Bundle
open Finset

variable {K R A : Type*} [Field K] [CharZero K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] {l k r : ℕ} (B : Bundle K R A l k r)

def coeff (t : K) := weight (l+k) k r B.V B.S t
def witness (t : K) := B.pull B.x + ∑ a, B.coeff t a • B.vector a
def Equation (t : K) := B.V * ((l+k).choose k : K) * t^(2*(k+r)) =
  B.S * (column (l+k) k r (Fin.last r) : K)

omit [CharZero K] in
include B in
theorem le : r ≤ l := by have := B.hk; have := B.rank; omega

omit [CharZero K] in
theorem last_coeff {t : K} (hv : B.V ≠ 0) (ht : t ≠ 0) (he : B.Equation t) :
    B.coeff t (Fin.last r) = ((l+k).choose k : K) * t^k :=
  weight_last _ _ _ hv ht he

theorem on_sum {t : K} (hv : B.V ≠ 0) (ht : t ≠ 0) (b : Fin (r+1)) (z : R) :
    B.testDegree t b z (∑ a, B.coeff t a • B.vector a) =
      (if b = Fin.last r then B.S/B.V else 0) * B.vertical b z -
      (if b = 0 then B.coeff t (Fin.last r) * B.tr (z*B.γ) else 0) := by
  simp only [map_sum,map_smul,smul_eq_mul,B.on_vector,mul_sub,sum_sub_distrib]
  congr 1
  · have := B.le
    rw [← weighted (l+k) k r (by omega) (S := B.S) hv ht b,sum_mul]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  by_cases hb : b = 0 <;> simp [hb]

omit [CharZero K] in
theorem top_vertical {z : R} (hz : ∃ c : K, z = algebraMap K R c) (hv : B.V ≠ 0) :
    B.S / B.V * B.vertical (Fin.last r) z = B.tr (z*B.x*B.γ) := by
  obtain ⟨c,rfl⟩ := hz
  rw [vertical,Fin.val_last,show k+r+r = 2*r+k by omega,mul_comm _ (algebraMap K R c),
    ← Algebra.smul_def,map_smul,mul_assoc (algebraMap K R c),← Algebra.smul_def,map_smul]
  change B.S / B.V * (c * B.V) = c * B.S
  rw [mul_comm c B.V,← mul_assoc,div_mul_cancel₀ _ hv,mul_comm]

theorem annihilates {t : K} (hv : B.V ≠ 0) (ht : t ≠ 0) (he : B.Equation t)
    (b : Fin (r+1)) (z : R) (hz : b = Fin.last r → ∃ c : K, z = algebraMap K R c) :
    B.testDegree t b z (B.witness t) = 0 := by
  rw [witness,map_add,B.on_x,B.on_sum hv ht,B.last_coeff hv ht he]
  have h : (if b = Fin.last r then B.S/B.V else 0) * B.vertical b z =
      if b = Fin.last r then B.tr (z*B.x*B.γ) else 0 := by
    split
    next e =>
      specialize hz e
      subst b
      exact B.top_vertical hz hv
    rw [zero_mul]
  rw [h]
  exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _)

def extract : A →ₗ[K] R := B.push.comp (LinearMap.mulRight K (B.ξ^(l-r)))

omit [CharZero K] in
theorem extract_test (a : Fin (r+1)) (z : R) :
    B.extract (B.test a.val z) = if a = Fin.last r then z else 0 := by
  change B.push (B.pull z * B.ξ^a.val * B.ξ^(l-r)) = _
  rw [mul_assoc,← pow_add,B.projection]
  have := B.le
  split
  next h => subst a; rw [Fin.val_last,Nat.add_sub_of_le this,B.at_top,mul_one]
  next h =>
    have hn : a.val ≠ r := fun e => h (Fin.ext e)
    rw [B.below _ (by omega),mul_zero]

omit [CharZero K] in
theorem extract_witness (t : K) : B.extract (B.witness t) = B.coeff t (Fin.last r) • (1 : R) := by
  have hn : (0 : Fin (r+1)) ≠ Fin.last r := by
    intro h
    have := congrArg Fin.val h
    exact B.hr.ne this
  have h0 : B.extract (B.pull B.x) = 0 := by
    simpa [test,hn] using B.extract_test 0 B.x
  rw [witness,map_add,h0,zero_add,map_sum,sum_eq_single_of_mem (Fin.last r) (mem_univ _)]
  · rw [map_smul,vector,extract_test,ite_eq_left rfl,Fin.val_last,Nat.sub_self,pow_zero]
  intro a _ ha
  rw [map_smul,vector,extract_test,ite_eq_right ha,smul_zero]

theorem witness_ne [Nontrivial R] {t : K} (hv : B.V ≠ 0) (ht : t ≠ 0)
    (he : B.Equation t) : B.witness t ≠ 0 := by
  intro h
  have hh := B.extract_witness t
  rw [h,map_zero,B.last_coeff hv ht he] at hh
  have hc : ((l+k).choose k : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  exact (smul_ne_zero (mul_ne_zero hc (pow_ne_zero _ ht)) one_ne_zero) hh.symm

end Nilsson.Wall.Bundle
