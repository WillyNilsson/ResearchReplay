import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.Idempotent
import RankNilLift

/-!
# RankDetZero

Lifting determinant-zero idempotent matrices through a surjective ring
homomorphism `φ : A →+* B` of commutative rings in which the product of any
two kernel elements vanishes. This covers the square-zero thickenings
modulo `t^(n+1)` → modulo `t^n` used in the manuscript (Section 12).

The lift is the `RankNilLift` lift `3M^2 - 2M^3`. Its determinant vanishes
because idempotence gives `det N ^ 2 = det N`. Naturality of `det` puts
`det N` in the kernel, and square-zero then gives `det N ^ 2 = 0`.
`B` is not required to be a domain.
-/

namespace RankDetZero

/-- An idempotent matrix whose image under `φ.mapMatrix` has zero
determinant has zero determinant itself, when kernel products vanish. -/
theorem det_zero_of_idem {A B : Type*} [CommRing A] [CommRing B]
    {n : Type*} [Fintype n] [DecidableEq n] (φ : A →+* B)
    (hker : ∀ a b, φ a = 0 → φ b = 0 → a * b = 0)
    (N : Matrix n n A) (hN : IsIdempotentElem N)
    (h : (φ.mapMatrix N).det = 0) : N.det = 0 := by
  have h2 : φ N.det = 0 := by
    rw [RingHom.map_det]
    exact h
  have h1 : N.det * N.det = N.det := by
    rw [← Matrix.det_mul, hN.eq]
  have h3 := hker _ _ h2 h2
  rw [h1] at h3
  exact h3

/-- Scope: one-step statement. `φ : A →+* B` is a surjective hom of
commutative rings with `a * b = 0` for all kernel elements `a, b`. Every
idempotent square matrix `M` over `B` with `det M = 0` lifts to an
idempotent `N` over `A` with `det N = 0` and `N.map φ = M`. -/
theorem idem_det_zero_lift {A B : Type*} [CommRing A] [CommRing B]
    {n : Type*} [Fintype n] [DecidableEq n] (φ : A →+* B)
    (hsurj : Function.Surjective φ)
    (hker : ∀ a b, φ a = 0 → φ b = 0 → a * b = 0)
    (M : Matrix n n B) (hM : IsIdempotentElem M) (hdet : M.det = 0) :
    ∃ N : Matrix n n A, IsIdempotentElem N ∧ N.det = 0 ∧ N.map φ = M := by
  obtain ⟨X, _hX, hidem, hmap⟩ :=
    RankNilLift.matrix_idempotent_lift φ hsurj hker M hM
  refine ⟨RankNilLift.f X, hidem, ?_, hmap⟩
  apply det_zero_of_idem φ hker _ hidem
  rw [RingHom.mapMatrix_apply, hmap, hdet]

/-- Scope: tower statement. The rings `R n` are commutative and indexed by
`ℕ`. The maps `φ n : R (n+1) →+* R n` are surjective, and products of
kernel elements vanish. Fix any finite square index type `ι`. Then every
idempotent `E0` over `R 0` with `det E0 = 0` extends to a compatible family
`E n` of idempotents with `det (E n) = 0` for every `n`. -/
theorem tower_idem_det_zero {R : ℕ → Type*} [∀ k, CommRing (R k)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ∀ k, R (k + 1) →+* R k) (hsurj : ∀ k, Function.Surjective (φ k))
    (hker : ∀ k a b, φ k a = 0 → φ k b = 0 → a * b = 0)
    (E0 : Matrix ι ι (R 0)) (hE0 : IsIdempotentElem E0) (hdet0 : E0.det = 0) :
    ∃ E : ∀ k, Matrix ι ι (R k), E 0 = E0 ∧ (∀ k, IsIdempotentElem (E k)) ∧
      (∀ k, (E k).det = 0) ∧ ∀ k, (E (k + 1)).map (φ k) = E k := by
  obtain ⟨E, h0, hidem, hcomp⟩ :=
    RankNilLift.tower_lift (R := fun k => Matrix ι ι (R k))
      (fun k => (φ k).mapMatrix)
      (fun k => RankNilLift.mapMatrix_surjective (φ k) (hsurj k))
      (fun k => RankNilLift.matrix_ker_sq (φ k) (hker k)) E0 hE0
  refine ⟨E, h0, hidem, ?_, fun k => hcomp k⟩
  intro k
  induction k with
  | zero =>
    rw [show E 0 = E0 from h0]
    exact hdet0
  | succ k ih =>
    exact det_zero_of_idem (φ k) (hker k) _ (hidem (k + 1))
      (by
        rw [show (φ k).mapMatrix (E (k + 1)) = E k from hcomp k]
        exact ih)

end RankDetZero

#print axioms RankDetZero.det_zero_of_idem
#print axioms RankDetZero.idem_det_zero_lift
#print axioms RankDetZero.tower_idem_det_zero
