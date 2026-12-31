module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Determinant

/-! Rational specialization of a family of square matrices with entries
bilinear in a vector and a collection of column operations. The two
sets of variables can be specialized simultaneously. -/
@[expose] public section
noncomputable section
namespace Nilsson.Descent
open Module LinearMap
open scoped TensorProduct

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
  (F : A → B → I → K)

open MvPolynomial

def pencil {R : Type*} [CommRing R] (f : K →+* R) (t : B → R) (c : I → A → R) :
    Matrix I I R :=
  Matrix.of (fun i j => ∑ a, c j a * ∑ b, t b * f (F a b i))

def universal : Matrix I I (MvPolynomial (B ⊕ I × A) K) :=
  pencil F C (fun b => X (.inl b)) (fun j a => X (.inr (j,a)))

theorem specialize (t : B → E) (c : I → A → E) :
    (aeval (Sum.elim t (fun p : I × A => c p.1 p.2))) (universal F).det =
      (pencil F (algebraMap K E) t c).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [universal,pencil]

theorem specialize_base (s : B ⊕ I × A → K) :
    (eval s) (universal F).det =
      (pencil F (RingHom.id K) (fun b => s (.inl b)) (fun j a => s (.inr (j,a)))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [universal,pencil]

theorem pencil_descent [Infinite K] (t : B → E) (c : I → A → E)
    (h : (pencil F (algebraMap K E) t c).det ≠ 0) :
    ∃ (x : B → K) (y : I → A → K), (pencil F (RingHom.id K) x y).det ≠ 0 := by
  by_contra! hz
  have he : (universal F).det = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [specialize_base,hz,map_zero]
  apply h
  rw [← specialize,he,map_zero]

end Nilsson.Descent
