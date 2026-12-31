module

public import Nilsson.RankBad
public import Nilsson.WallRealization
import Mathlib.Tactic.Ring

/-! Join the numerical defect, the trace obstruction and the projective wall. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap Wall

universe w
variable {F K V R Z : Type*} [Field F] [Field K] [CharZero K] [Algebra F K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module F V] [IsScalarTower F K V]
  [CommRing R] [Algebra K R]
  {J : Actions F K V} {P : Pairing K V} {d r : ℕ} {S : Square J P R Z d}

/-- A realization of one class. The total ring and relative dimension
may both depend on the class. -/
structure Cover {H x α : R} {k r : ℕ} (h : Primitive H x α k r) (tr : R →ₗ[K] K) where
  l : ℕ
  A : Type w
  [ring : CommRing A]
  [alg : Algebra K A]
  data : Realization K R A l k r H α
  grade : Grading (data.bundle h tr)

attribute [instance] Cover.ring Cover.alg

/-- Identify the tensor square with the cup-product model on X². -/
structure Cup (S : Square J P R Z d) (r : ℕ) where
  hd : 0 < d
  hr : 0 < r
  H : R
  tr : R →ₗ[K] K
  sign : P.σ = (-1:K)^r
  act : ∀ a, S.H a = H * a
  form : ∀ a b, S.degree a b = tr (a*b)
  volume : ℚ
  pos : 0 < volume
  integral : tr (H^(2*r+2*d)) = (volume:K)

namespace Cup
variable (C : Cup S r)

omit [CharZero K] [FiniteDimensional K V] in
theorem power (a : R) (n : ℕ) : (S.H^n) a = C.H^n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,C.act,ih,pow_succ',mul_assoc]

include C in
omit [CharZero K] [FiniteDimensional K V] in
theorem sign_sq : P.σ * P.σ = 1 := by
  rw [C.sign,← mul_pow,neg_one_mul,neg_neg,one_pow]

def mass (J : Actions F K V) (d N : ℕ) : ℚ :=
  (N:ℚ)^2 * ((defect J : ℚ) / (2*d).choose d)

variable {α x : R}
omit [FiniteDimensional K V] in
theorem scaled_square (h : Primitive C.H x α (2*d) r)
    (D : Cover h C.tr)
    (he : P.σ * S.degree x α = (defect J : K) / ((2*d).choose d : K)) :
    (D.data.bundle h C.tr).S = (-1:K)^r * (mass J d D.data.N : K) := by
  rw [C.form] at he
  rw [Realization.square,mass,← C.sign]
  push_cast
  rw [← he]
  calc
    _ = P.σ * P.σ * ((D.data.N:K)^2 * C.tr (x*α)) := by rw [C.sign_sq,one_mul]
    _ = _ := by ring

omit [FiniteDimensional K V] in
theorem numerical (h : Primitive C.H x α (2*d) r) (D : Cover h C.tr)
    (hz : ∀ z, S.intersection z α = 0) :
    ∀ i, 0 < i → ∀ z, S.intersection z (D.data.char.c i) = 0 := by
  intro i hi z
  rw [D.data.single i hi h]
  split <;> simp [hz]

end Cup
end Nilsson.CycleRank
