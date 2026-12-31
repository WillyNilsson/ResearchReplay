module

public import Nilsson.JointTests
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Twisted Chern classes for the two bounds in real.tex

The signed rational coefficient α absorbs the choice of bundle.
The input for twisting is the splitting-principle formula in all
degrees. The two coefficients in `bd` and the vanishing of the top
class on the test vector are derived below.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealBounds

open Finset

def constant (a : ℚ) (d l : ℕ) : ℚ :=
  ((d+l+1 : ℕ) : ℚ) * ((d+l).choose d : ℚ) * a^d

def slope (α : ℚ) (l : ℕ) : ℚ := α * ((l+1:ℕ) : ℚ)

def boundValue {K : Type*} [Field K] (a α : ℚ) (d l : ℕ) (y : K) : K :=
  (constant a d l : K) + (slope α l : K) * y

variable {K T : Type*} [Field K] [CharZero K] [CommRing T] [Algebra K T]

/-- At s=d+l, the initial bundle has rank s+1. The base of this bundle
has two even operators H and z and a test vector u. Only the action
of the even operators is modeled by ring multiplication. -/
structure Twist (T : Type*) [CommRing T] [Algebra K T]
    (a α : ℚ) (d l : ℕ) (y : K) where
  H : T
  z : T
  C : T
  u : T
  hd : 0 < d
  nonzero : u ≠ 0
  primitive : H^(d+1)*u = 0
  test : C*u = algebraMap K T y * (H^d*u)
  nil : z^(l+1) = 0
  b : ℕ → T
  c : ℕ → T
  trivial : b 0 = 1
  cycle : b d = algebraMap K T (α:K) * C
  vanish : ∀ j ≤ d+l+1, j ≠ 0 → j ≠ d → b j = 0
  twist : ∀ j ≤ d+l+1, c j = ∑ m ∈ range (j+1),
    ((d+l+1-m).choose (j-m) : T) * (algebraMap K T (a:K) * H + z)^(j-m) * b m

namespace Twist

variable {a α : ℚ} {d l : ℕ} {y : K} (P : Twist T a α d l y)

def D := algebraMap K T (a:K) * P.H + P.z

omit [CharZero K] in
theorem unit : P.c 0 = 1 := by
  rw [P.twist _ (by omega)]
  simp [P.trivial]

omit [CharZero K] in
theorem two_terms {j : ℕ} (hj : d ≤ j) (ht : j ≤ d+l+1) :
    P.c j = ((d+l+1).choose j : T) * P.D^j +
      ((l+1).choose (j-d) : T) * P.D^(j-d) * (algebraMap K T (α:K) * P.C) := by
  have hd := P.hd
  let f (m : ℕ) := ((d+l+1-m).choose (j-m) : T) * P.D^(j-m) * P.b m
  rw [P.twist j ht]
  change ∑ m ∈ range (j+1), f m = _
  rw [← add_sum_erase _ _ (mem_range.mpr (show 0 < j+1 by omega)),
    sum_eq_single_of_mem d (mem_erase.mpr ⟨hd.ne',mem_range.mpr (by omega)⟩)]
  · unfold f
    rw [P.trivial, P.cycle, Nat.sub_zero, Nat.sub_zero, mul_one, show d+l+1-d = l+1 by omega]
  intro m hm hmd
  obtain ⟨hm0,hm⟩ := mem_erase.mp hm
  have hmj := mem_range.mp hm
  unfold f
  rw [P.vanish m (by omega) hm0 hmd, mul_zero]

omit [CharZero K] in
theorem penultimate :
    P.c (d+l) = ((d+l+1 : ℕ) : T) * P.D^(d+l) +
      ((l+1 : ℕ) : T) * P.D^l * (algebraMap K T (α:K)*P.C) := by
  rw [P.two_terms (by omega) (by omega), Nat.add_sub_cancel_left,
    Nat.choose_succ_self_right, Nat.choose_succ_self_right]

omit [CharZero K] in
theorem top :
    P.c (d+l+1) = P.D^(d+l+1) + P.D^(l+1) * (algebraMap K T (α:K)*P.C) := by
  rw [P.two_terms (by omega) le_rfl, show d+l+1-d=l+1 by omega,
    Nat.choose_self, Nat.choose_self, Nat.cast_one, one_mul, one_mul]

omit [CharZero K] in
theorem scaled_primitive : (algebraMap K T (a:K) * P.H)^(d+1) * P.u = 0 := by
  rw [mul_pow, mul_assoc, P.primitive, mul_zero]

omit [CharZero K] in
theorem cycle_primitive : (algebraMap K T (a:K) * P.H)^1 * (P.C*P.u) = 0 := by
  rw [pow_one, P.test, mul_assoc, mul_left_comm P.H, ← mul_assoc P.H, ← pow_succ',
    P.primitive, mul_zero, mul_zero]

omit [CharZero K] in
theorem mixed_action :
    P.D^l * (P.C*P.u) = algebraMap K T y * (P.z^l * (P.H^d * P.u)) := by
  have he := Hodge.power_top _ P.z _ 0 l P.cycle_primitive (by rw [P.nil, zero_mul])
  rw [zero_add, Nat.choose_zero_right, one_smul, pow_zero, one_mul] at he
  rw [D, he, P.test, mul_left_comm]

omit [CharZero K] in
theorem kill : P.c (d+l+1) * P.u = 0 := by
  have he := Hodge.power_beyond _ P.z _ d l P.scaled_primitive (by rw [P.nil, zero_mul])
  have hc := Hodge.power_beyond _ P.z _ 0 l P.cycle_primitive (by rw [P.nil, zero_mul])
  rw [zero_add] at hc
  rw [P.top, add_mul, mul_assoc, mul_assoc, mul_left_comm (P.D^(l+1))]
  unfold D
  rw [he, hc, mul_zero, zero_add]

theorem action : P.c (d+l) * P.u =
    algebraMap K T (boundValue a α d l y) * (P.z^l * (P.H^d * P.u)) := by
  have he := Hodge.power_top _ P.z _ d l P.scaled_primitive (by rw [P.nil, zero_mul])
  rw [nsmul_eq_mul, mul_pow] at he
  change P.D^(d+l) * P.u = _ at he
  rw [P.penultimate, add_mul, mul_assoc, he,
    show ((l+1 : ℕ) : T) * P.D^l * (algebraMap K T (α:K) * P.C) * P.u =
      ((l+1 : ℕ) : T) * algebraMap K T (α:K) * (P.D^l * (P.C*P.u)) by ring, P.mixed_action]
  simp only [boundValue, constant, slope, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    map_add, map_mul, map_pow, map_natCast]
  ring

end Twist
end Nilsson.RealBounds

#print axioms Nilsson.RealBounds.Twist.action
#print axioms Nilsson.RealBounds.Twist.kill
