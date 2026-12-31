import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# RankNilLift

Idempotent lifting through square-zero extensions via `f(x) = 3x^2 - 2x^3`.
This works in any (possibly noncommutative) unital ring, with no assumption
on the characteristic. It mirrors the "compatible solutions at all finite
orders" step of the manuscript (Section 12).
-/

namespace RankNilLift

/-- The lifting polynomial `f(x) = 3x^2 - 2x^3`. -/
def f {R : Type*} [Ring R] (x : R) : R := 3 * x ^ 2 - 2 * x ^ 3

/-- `f(x) - x = -(2x - 1)(x^2 - x)`. -/
theorem f_sub_self {R : Type*} [Ring R] (x : R) :
    f x - x = -(2 * x - 1) * (x ^ 2 - x) := by
  unfold f
  noncomm_ring

/-- `f(x)^2 - f(x) = (x^2 - x)^2 (4x^2 - 4x - 3)`. -/
theorem f_sq_sub {R : Type*} [Ring R] (x : R) :
    f x ^ 2 - f x = (x ^ 2 - x) ^ 2 * (4 * x ^ 2 - 4 * x - 3) := by
  unfold f
  noncomm_ring

/-- `f` fixes idempotents. -/
theorem f_fixed {R : Type*} [Ring R] {x : R} (hx : IsIdempotentElem x) : f x = x := by
  have h := f_sub_self x
  rw [sq, hx.eq, sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

/-- If `φ x = e` with `e` idempotent, then `φ (f x) = e`. -/
theorem lift_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {e : S}
    (he : IsIdempotentElem e) {x : R} (hx : φ x = e) : φ (f x) = e := by
  have he2 : e ^ 2 = e := by rw [sq]; exact he
  have he3 : e ^ 3 = e := by rw [pow_succ, he2]; exact he
  simp only [f, map_sub, map_mul, map_pow, map_ofNat, hx, he2, he3]
  noncomm_ring

/-- One-step lifting: for a ring hom whose kernel squares to zero, `f x` is an
idempotent whenever `φ x` is idempotent. -/
theorem lift_isIdem {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (hker : ∀ a, φ a = 0 → a * a = 0) {e : S} (he : IsIdempotentElem e)
    {x : R} (hx : φ x = e) : IsIdempotentElem (f x) := by
  have hz : φ (x ^ 2 - x) = 0 := by
    rw [map_sub, map_pow, hx, sq]
    exact sub_eq_zero.mpr he
  have hsq : (x ^ 2 - x) ^ 2 = 0 := by
    rw [sq]
    exact hker _ hz
  have h := f_sq_sub x
  rw [hsq, zero_mul, sq] at h
  exact sub_eq_zero.mp h

/-- Scope: full one-step statement. Surjective unital ring hom with square-zero
kernel; every idempotent of `S` lifts to an idempotent of `R` (namely `f x` for
any preimage `x`). -/
theorem lift_exists {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (hsurj : Function.Surjective φ) (hker : ∀ a, φ a = 0 → a * a = 0)
    {e : S} (he : IsIdempotentElem e) :
    ∃ y : R, IsIdempotentElem y ∧ φ y = e := by
  obtain ⟨x, hx⟩ := hsurj e
  exact ⟨f x, lift_isIdem φ hker he hx, lift_map φ he hx⟩

/-- Recursive construction along a tower, using the subtype of idempotents and
classical choice of preimages, followed by `f`. -/
noncomputable def towerLift {R : ℕ → Type*} [∀ n, Ring (R n)]
    (φ : ∀ n, R (n + 1) →+* R n) (hsurj : ∀ n, Function.Surjective (φ n))
    (hker : ∀ n a, φ n a = 0 → a * a = 0) (e0 : R 0) (he0 : IsIdempotentElem e0) :
    (n : ℕ) → {x : R n // IsIdempotentElem x} := fun n =>
  Nat.rec (motive := fun n => {x : R n // IsIdempotentElem x}) ⟨e0, he0⟩
    (fun k p => ⟨f (Classical.choose (hsurj k p.1)),
      lift_isIdem (φ k) (hker k) p.2 (Classical.choose_spec (hsurj k p.1))⟩) n

/-- Scope: tower statement. For an ℕ-indexed tower of surjective square-zero
extensions `R (n+1) → R n` (dependent family of rings), every idempotent of
`R 0` extends to a compatible system of idempotents. -/
theorem tower_lift {R : ℕ → Type*} [∀ n, Ring (R n)]
    (φ : ∀ n, R (n + 1) →+* R n) (hsurj : ∀ n, Function.Surjective (φ n))
    (hker : ∀ n a, φ n a = 0 → a * a = 0) (e0 : R 0) (he0 : IsIdempotentElem e0) :
    ∃ E : ∀ n, R n, E 0 = e0 ∧ (∀ n, IsIdempotentElem (E n)) ∧
      ∀ n, φ n (E (n + 1)) = E n := by
  refine ⟨fun n => (towerLift φ hsurj hker e0 he0 n).1, rfl,
    fun n => (towerLift φ hsurj hker e0 he0 n).2, fun n => ?_⟩
  show φ n (f (Classical.choose (hsurj n (towerLift φ hsurj hker e0 he0 n).1)))
    = (towerLift φ hsurj hker e0 he0 n).1
  exact lift_map (φ n) (towerLift φ hsurj hker e0 he0 n).2
    (Classical.choose_spec (hsurj n (towerLift φ hsurj hker e0 he0 n).1))

/-- Entrywise map of a surjective ring hom is surjective on matrices. -/
theorem mapMatrix_surjective {A B : Type*} [CommRing A] [CommRing B]
    {n : Type*} [Fintype n] [DecidableEq n] (ψ : A →+* B)
    (hsurj : Function.Surjective ψ) :
    Function.Surjective (ψ.mapMatrix : Matrix n n A →+* Matrix n n B) := by
  intro N
  refine ⟨Matrix.of fun i j => Classical.choose (hsurj (N i j)), ?_⟩
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  exact Classical.choose_spec (hsurj (N i j))

/-- If products of any two kernel entries vanish, the matrix kernel squares to zero. -/
theorem matrix_ker_sq {A B : Type*} [CommRing A] [CommRing B]
    {n : Type*} [Fintype n] [DecidableEq n] (ψ : A →+* B)
    (hker : ∀ a b, ψ a = 0 → ψ b = 0 → a * b = 0) :
    ∀ M : Matrix n n A, (ψ.mapMatrix : Matrix n n A →+* Matrix n n B) M = 0 →
      M * M = 0 := by
  intro M hM
  have h : ∀ i j, ψ (M i j) = 0 := fun i j => by
    have := congrFun (congrFun hM i) j
    simpa using this
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero (fun k _ => hker _ _ (h i k) (h k j))

/-- Scope: matrix specialization of the one-step statement over commutative rings,
via `Matrix.map`, assuming the product of any two kernel entries is zero. -/
theorem matrix_idempotent_lift {A B : Type*} [CommRing A] [CommRing B]
    {n : Type*} [Fintype n] [DecidableEq n] (ψ : A →+* B)
    (hsurj : Function.Surjective ψ)
    (hker : ∀ a b, ψ a = 0 → ψ b = 0 → a * b = 0)
    (P0 : Matrix n n B) (hP0 : IsIdempotentElem P0) :
    ∃ M : Matrix n n A, M.map ψ = P0 ∧ IsIdempotentElem (f M) ∧ (f M).map ψ = P0 := by
  obtain ⟨M, hM⟩ := mapMatrix_surjective (n := n) ψ hsurj P0
  exact ⟨M, hM,
    lift_isIdem (ψ.mapMatrix : Matrix n n A →+* Matrix n n B) (matrix_ker_sq ψ hker) hP0 hM,
    lift_map (ψ.mapMatrix : Matrix n n A →+* Matrix n n B) hP0 hM⟩

end RankNilLift

#print axioms RankNilLift.f_sub_self
#print axioms RankNilLift.f_sq_sub
#print axioms RankNilLift.lift_exists
#print axioms RankNilLift.tower_lift
#print axioms RankNilLift.matrix_idempotent_lift
