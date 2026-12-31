module

public import Nilsson.WallBundle
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A class concentrated in the Chern character, its twist by a line
bundle, and Newton's identities for all positive Chern classes. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall
open Finset

variable {K R : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]

def shift (K : Type*) [Field K] [Algebra K R] (a : R) (D : ℕ → R) (n : ℕ) :=
  ∑ i ∈ range (n+1), (((n-i).factorial : K)⁻¹) • (D i * a^(n-i))

omit [CharZero K] in
theorem shift_eq {H : R} {D : ℕ → R} (h : ∀ i, H * D i = 0)
    (a : K) (n : ℕ) : shift K (a • H) D n = D n := by
  rw [shift,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp
  intro i hi he
  have hn := mem_range.mp hi
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
  rw [hj,pow_succ',← mul_assoc,mul_smul_comm,mul_comm (D i),h,smul_zero,zero_mul,smul_zero]

structure Chern (K R : Type*) [Field K] [CommRing R] [Algebra K R]
    (H β : R) (p : ℕ) where
  D : ℕ → R
  prescribed : ∀ i, D i = if i = p then
    ((-1:K)^(p-1) / (p-1).factorial) • β else 0
  a : K
  ch : ℕ → R
  twist : ∀ n : ℕ, ch (n+1) = shift K (a • H) D (n+1)
  c : ℕ → R
  unit : c 0 = 1
  newton : ∀ n, ((n+1:ℕ) : K) • c (n+1) =
    ∑ j ∈ range (n+1), ((-1:K)^j * (j+1).factorial) • (c (n-j) * ch (j+1))

namespace Chern
variable {H β : R} {p : ℕ} (C : Chern K R H β p)

omit [CharZero K] in
theorem character (h : H*β = 0) (n : ℕ) : C.ch (n+1) =
    if n+1 = p then ((-1:K)^(p-1) / (p-1).factorial) • β else 0 := by
  rw [C.twist,shift_eq _ C.a,C.prescribed]
  intro i
  rw [C.prescribed]
  split <;> simp [h]

theorem contribution (h : H*β = 0) (n j : ℕ) :
    ((-1:K)^j * (j+1).factorial) • (C.c (n-j) * C.ch (j+1)) =
      if j+1 = p then (p:K) • (C.c (n-j) * β) else 0 := by
  rw [C.character h]
  split
  next he =>
    subst p
    rw [mul_smul_comm,smul_smul,Nat.add_sub_cancel]
    congr 1
    have hu : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [Nat.factorial_succ,Nat.cast_mul]
    field_simp
    rw [← pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow]
  simp

theorem recurrence (hp : 0 < p) (h : H*β = 0) (n : ℕ) :
    ((n+1:ℕ) : K) • C.c (n+1) =
      if p ≤ n+1 then (p:K) • (C.c (n-(p-1))*β) else 0 := by
  rw [C.newton]
  simp_rw [C.contribution h]
  simp only [show ∀ j, j+1 = p ↔ p-1 = j from fun j => by omega,
    sum_ite_eq,mem_range,show p-1 < n+1 ↔ p ≤ n+1 by omega]

/-- Every positive Chern class except the indicated one vanishes. -/
theorem single (hp : 0 < p) (h : H*β = 0) (hβ : β*β = 0) (i : ℕ) (hi : 0 < i) :
    C.c i = if i = p then β else 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    apply smul_right_injective (M := R) (Nat.cast_ne_zero (R := K) |>.mpr hi.ne')
    dsimp only
    rw [C.recurrence hp h n]
    rcases lt_trichotomy p (n+1) with hl | he | hg
    · rw [ite_eq_left hl.le,ite_eq_right hl.ne',smul_zero,
        ih (n-(p-1)) (by omega) (by omega)]
      split <;> simp [hβ]
    · rw [ite_eq_left he.le,ite_eq_left he.symm,Nat.succ_eq_add_one,← he,
        show n-(p-1) = 0 by omega,C.unit,one_mul]
    rw [ite_eq_right (not_le.mpr hg),ite_eq_right hg.ne,smul_zero]

end Chern
end Nilsson.Wall
