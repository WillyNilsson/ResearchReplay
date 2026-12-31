import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# ConicEuler

Formal version of the projective bundle Chern computation behind
`e(X) = 2 e(S) - (K + Δ) Δ`.

Setup (encoding of the geometry, a precise hypothesis rather than a theorem):
* `R` is the Chow/cohomology ring of the base surface `S`.
* `A` is the ring of the projective bundle `P(V)`. It is a commutative `R`-algebra.
* `z = c_1(O(1))`. The classes `m = c_1(M)`, `v = c_1(V)` and `w = c_2(V)` live in `R`.
* `L : A →ₗ[R] R` is the push-forward. It is `R`-linear (projection formula),
  *not* `A`-linear. It satisfies `L 1 = L z = 0`, `L z² = 1`, `L z³ = -v`
  and `L z⁴ = v² - w`.

The Betti-number relation from Gauss–Bonnet and duality (with `b₁ = 0`) and
`e(S) = 12` (when `ρ(S) = 10`) enter as explicit hypotheses in the last theorem.
-/

namespace ConicEuler

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Hypersurface class `B = 2z + m`. -/
def B (m : R) (z : A) : A := 2 * z + algebraMap R A m

/-- `r₁ = z + v - m`. -/
def r1 (m v : R) (z : A) : A := z + algebraMap R A (v - m)

/-- `r₂ = z² + m z + w - m v + m²`. -/
def r2 (m v w : R) (z : A) : A :=
  z ^ 2 + algebraMap R A m * z + algebraMap R A (w - m * v + m ^ 2)

/-- `r₃ = -B r₂`. -/
def r3 (m v w : R) (z : A) : A := -(B m z * r2 m v w z)

lemma B_r1 (m v : R) (z : A) :
    B m z * r1 m v z
      = (2 : R) • z ^ 2 + (v + v - m) • z + (m * (v - m)) • (1 : A) := by
  simp only [B, r1, Algebra.smul_def, map_add, map_sub, map_mul, map_pow,
    map_ofNat, mul_one]
  ring

lemma B_r2 (m v w : R) (z : A) :
    B m z * r2 m v w z
      = (2 : R) • z ^ 3 + (3 * m) • z ^ 2
        + (2 * (w - m * v + m ^ 2) + m ^ 2) • z
        + (m * (w - m * v + m ^ 2)) • (1 : A) := by
  simp only [B, r2, Algebra.smul_def, map_add, map_sub, map_mul, map_pow,
    map_ofNat, mul_one]
  ring

lemma B_r3 (m v w : R) (z : A) :
    B m z * r3 m v w z
      = (-4 : R) • z ^ 4 + (-(8 * m)) • z ^ 3
        + (-(4 * (w - m * v + m ^ 2) + 5 * m ^ 2)) • z ^ 2
        + (-(4 * m * (w - m * v + m ^ 2) + m ^ 3)) • z
        + (-(m ^ 2 * (w - m * v + m ^ 2))) • (1 : A) := by
  simp only [r3, B, r2, Algebra.smul_def, map_add, map_sub, map_mul, map_pow,
    map_neg, map_ofNat, mul_one]
  ring

/-- `f_*(B r₁) = 2`. -/
theorem push_r1 (m v : R) (z : A) (L : A →ₗ[R] R)
    (hL1 : L 1 = 0) (hLz : L z = 0) (hLz2 : L (z ^ 2) = 1) :
    L (B m z * r1 m v z) = 2 := by
  rw [B_r1]
  simp only [map_add, map_smul, smul_eq_mul, hL1, hLz, hLz2]
  ring

/-- `f_*(B r₂) = 3m - 2v = Δ`. -/
theorem push_r2 (m v w : R) (z : A) (L : A →ₗ[R] R)
    (hL1 : L 1 = 0) (hLz : L z = 0) (hLz2 : L (z ^ 2) = 1)
    (hLz3 : L (z ^ 3) = -v) :
    L (B m z * r2 m v w z) = 3 * m - 2 * v := by
  rw [B_r2]
  simp only [map_add, map_smul, smul_eq_mul, hL1, hLz, hLz2, hLz3]
  ring

/-- `f_*(B r₃) = -Δ²` with the sign. -/
theorem push_r3 (m v w : R) (z : A) (L : A →ₗ[R] R)
    (hL1 : L 1 = 0) (hLz : L z = 0) (hLz2 : L (z ^ 2) = 1)
    (hLz3 : L (z ^ 3) = -v) (hLz4 : L (z ^ 4) = v ^ 2 - w) :
    L (B m z * r3 m v w z) = -(3 * m - 2 * v) ^ 2 := by
  rw [B_r3]
  simp only [map_add, map_smul, smul_eq_mul, hL1, hLz, hLz2, hLz3, hLz4]
  ring

/-- With the tangent classes `c₁, c₂` of the base:
`f_*(B (r₃ + c₁ r₂ + c₂ r₁)) = -Δ² + c₁ Δ + 2 c₂`. -/
theorem push_total (m v w c1 c2 : R) (z : A) (L : A →ₗ[R] R)
    (hL1 : L 1 = 0) (hLz : L z = 0) (hLz2 : L (z ^ 2) = 1)
    (hLz3 : L (z ^ 3) = -v) (hLz4 : L (z ^ 4) = v ^ 2 - w) :
    L (B m z * (r3 m v w z + algebraMap R A c1 * r2 m v w z
        + algebraMap R A c2 * r1 m v z))
      = -(3 * m - 2 * v) ^ 2 + c1 * (3 * m - 2 * v) + 2 * c2 := by
  have h : B m z * (r3 m v w z + algebraMap R A c1 * r2 m v w z
        + algebraMap R A c2 * r1 m v z)
      = B m z * r3 m v w z + c1 • (B m z * r2 m v w z)
        + c2 • (B m z * r1 m v z) := by
    simp only [Algebra.smul_def]
    ring
  rw [h, map_add, map_add, map_smul, map_smul,
    push_r3 m v w z L hL1 hLz hLz2 hLz3 hLz4,
    push_r2 m v w z L hL1 hLz hLz2 hLz3,
    push_r1 m v z L hL1 hLz hLz2, smul_eq_mul, smul_eq_mul]
  ring

/-- Euler formula `e(X) = 2 e(S) - (K + Δ) Δ` at the level of classes, using
`c₁(T_S) = -K` and `c₂(T_S) = c2`. -/
theorem euler_formula (m v w K c2 : R) (z : A) (L : A →ₗ[R] R)
    (hL1 : L 1 = 0) (hLz : L z = 0) (hLz2 : L (z ^ 2) = 1)
    (hLz3 : L (z ^ 3) = -v) (hLz4 : L (z ^ 4) = v ^ 2 - w) :
    L (B m z * (r3 m v w z + algebraMap R A (-K) * r2 m v w z
        + algebraMap R A c2 * r1 m v z))
      = 2 * c2 - (K + (3 * m - 2 * v)) * (3 * m - 2 * v) := by
  rw [push_total m v w (-K) c2 z L hL1 hLz hLz2 hLz3 hLz4]
  ring

/-- Scope: consequence for `b₃`. `deg` is the degree map on the base. The hypotheses
are `deg c₂ = e(S) = 12` (since `ρ(S) = 10`), the vanishing input intersection
`deg((K+Δ)Δ) = 0`, `b₂ = 11` and the Gauss–Bonnet/duality relation
`e(X) = 2 + 2 b₂ - b₃` (with `b₁ = 0`). These yield `b₃ = 0`. -/
theorem b3_vanishes (m v w K c2 : R) (z : A) (L : A →ₗ[R] R)
    (hL1 : L 1 = 0) (hLz : L z = 0) (hLz2 : L (z ^ 2) = 1)
    (hLz3 : L (z ^ 3) = -v) (hLz4 : L (z ^ 4) = v ^ 2 - w)
    (deg : R →+ ℤ) (b2 b3 : ℤ) (hb2 : b2 = 11) (heS : deg c2 = 12)
    (hint : deg ((K + (3 * m - 2 * v)) * (3 * m - 2 * v)) = 0)
    (hGB : deg (L (B m z * (r3 m v w z + algebraMap R A (-K) * r2 m v w z
        + algebraMap R A c2 * r1 m v z))) = 2 + 2 * b2 - b3) :
    b3 = 0 := by
  rw [euler_formula m v w K c2 z L hL1 hLz hLz2 hLz3 hLz4] at hGB
  have e : 2 * c2 - (K + (3 * m - 2 * v)) * (3 * m - 2 * v)
      = c2 + c2 - (K + (3 * m - 2 * v)) * (3 * m - 2 * v) := by ring
  rw [e, map_sub, map_add, heS, hint] at hGB
  subst hb2
  linarith

end ConicEuler

#print axioms ConicEuler.push_r1
#print axioms ConicEuler.push_r2
#print axioms ConicEuler.push_r3
#print axioms ConicEuler.push_total
#print axioms ConicEuler.euler_formula
#print axioms ConicEuler.b3_vanishes
