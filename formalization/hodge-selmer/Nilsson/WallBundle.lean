module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! Projective bundle coefficients for a single Chern class.
We write l for the relative dimension, so the bundle rank is l+1. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall

structure Bundle (K R A : Type*) [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] (l k r : ℕ) where
  hr : 0 < r
  hk : 0 < k
  rank : r+k ≤ l+1
  H : R
  x : R
  γ : R
  ξ : A
  pull : R →ₐ[K] A
  push : A →ₗ[K] R
  tr : R →ₗ[K] K
  raise : H^k * x = γ
  primitive : H * γ = 0
  relation : ξ^(l+1) = -(pull γ * ξ^(l+1-(r+k)))
  projection : ∀ a z, push (pull a * z) = a * push z
  below : ∀ j < l, push (ξ^j) = 0
  at_top : push (ξ^l) = 1

namespace Bundle
variable {K R A : Type*} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] {l k r : ℕ} (B : Bundle K R A l k r)

def degree : A →ₗ[K] K := B.tr.comp B.push
def V := B.tr (B.H^(2*r+k))
def S := B.tr (B.x * B.γ)

theorem kill {j : ℕ} (hj : 0 < j) : B.H^j * B.γ = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ,mul_assoc,B.primitive,mul_zero]

theorem square_zero : B.γ * B.γ = 0 := by
  calc B.γ * B.γ = B.H^k * B.x * B.γ := by rw [B.raise]
       _ = 0 := by rw [mul_right_comm,B.kill B.hk,zero_mul]

theorem higher {n : ℕ} (h : l < n) :
    B.push (B.ξ^n) = -(B.γ * B.push (B.ξ^(n-(r+k)))) := by
  rw [show n = l+1+(n-(l+1)) from (Nat.add_sub_of_le h).symm,pow_add,B.relation,
    neg_mul,mul_assoc,← pow_add,map_neg,B.projection]
  have := B.rank
  rw [show l+1-(r+k)+(n-(l+1)) = l+1+(n-(l+1))-(r+k) by omega]

/-- Every pushforward of a power, including powers outside the top degree. -/
theorem push_power (n : ℕ) :
    B.push (B.ξ^n) = (if n = l then 1 else 0) - (if n = l+(r+k) then B.γ else 0) := by
  have := B.hk
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n l with hn | rfl | hn
    · rw [B.below n hn,ite_eq_right hn.ne,ite_eq_right (by omega),sub_zero]
    · rw [B.at_top,ite_eq_left rfl,ite_eq_right (by omega),sub_zero]
    rw [B.higher hn,ih _ (by omega),ite_eq_right hn.ne',zero_sub,mul_sub]
    by_cases he : n = l+(r+k)
    · rw [ite_eq_left he,ite_eq_left (by omega),ite_eq_right (by omega),mul_one,mul_zero,sub_zero]
    rw [ite_eq_right he,ite_eq_right (by have := B.rank; omega),mul_zero]
    split <;> simp [B.square_zero]

def test (b : ℕ) (z : R) := B.pull z * B.ξ^b
def op (t : K) := B.ξ + t • B.pull B.H
def vector (a : Fin (r+1)) := B.test a.val (B.H^(r-a.val))

theorem test_mul (a b : ℕ) (y z : R) :
    B.test a y * B.test b z = B.test (a+b) (y*z) := by
  simp only [test,pow_add,map_mul]
  ac_rfl

theorem push_test (a : ℕ) (y : R) :
    B.push (B.test a y) = y * B.push (B.ξ^a) := B.projection y _

end Bundle
end Nilsson.Wall
