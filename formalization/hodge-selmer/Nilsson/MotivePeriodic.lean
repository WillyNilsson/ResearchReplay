module

public import Nilsson.MotivePolynomial
import Mathlib.Tactic.Abel

/-! The finite-order consequence for automorphisms in mixed.tex. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {A : Type*} [Ring A]

theorem iterate_affine {a b : A} (h : (a-1)^2*b = 0) (n : ℕ) :
    a^n*b = b + n • ((a-1)*b) := by
  have he : a*((a-1)*b) = (a-1)*b := by
    rwa [sq,mul_assoc,sub_mul,one_mul,sub_eq_zero] at h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,mul_add,mul_smul_comm,he,succ_nsmul]
    rw [sub_mul,one_mul]
    abel

theorem finite_order [Algebra ℚ A] (a : A) (nil : IsNilpotent (a-1))
    {n : ℕ} (hn : 0 < n) (h : a^n = 1) : a = 1 := by
  obtain ⟨k,hk⟩ := nil
  have hv : (a-1)^(k+1) = 0 := by rw [pow_succ,hk,zero_mul]
  clear hk
  induction k with
  | zero => rwa [Nat.zero_add,pow_one,sub_eq_zero] at hv
  | succ k ih =>
    have hh : (a-1)^2 * (a-1)^k = 0 := by
      rw [← pow_add,Nat.add_comm]
      exact hv
    have he := iterate_affine hh n
    rw [h,one_mul,eq_comm,add_eq_left,← pow_succ'] at he
    apply ih
    have he' : (n:ℚ) • (a-1)^(k+1) = 0 := by rwa [Nat.cast_smul_eq_nsmul]
    rw [← inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℚ) ≠ 0) ((a-1)^(k+1)),
      he',smul_zero]

variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive C] [Preadditive D] [Preadditive R] [Linear ℚ C]
    {H : C ⥤ D} [H.Additive] [H.Full] {Q : D ⥤ R} [Q.Additive]
    {M : C} {L : ℕ → C} {r : ℕ} {U : C → Prop}

theorem Cut.periodic {k : ℕ} (T : Cut H Q U) (neg : Negative U L r)
    (bound : Bound H M k) (x : End M) {n : ℕ} (hn : 0 < n) (h : x^n = 1)
    (fixed : action (H ⋙ Q) M x = 1) : chow L r x = 1 := by
  have hx := T.to_chow neg bound (x-1) (by rw [map_sub,map_one,fixed,sub_self])
  have he : chow L r (x-1) = chow L r x - 1 := by
    rw [eq_sub_iff_add_eq,← chow_one L r (M:=M),← chow_add,sub_add_cancel]
  rw [he] at hx
  exact finite_order _ ⟨k,hx⟩ hn (by rw [← chow_pow,h,chow_one])

end Nilsson.Motive
