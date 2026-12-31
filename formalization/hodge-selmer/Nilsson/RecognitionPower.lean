module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Coordinates of tensor powers in a fixed basis. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]

abbrev Word (I : Type*) (n : ℕ) := Fin n → I
abbrev Tensor (K I : Type*) (n : ℕ) := Word I n → K

def power (g : Matrix I I A) (n : ℕ) : Matrix (Word I n) (Word I n) A :=
  Matrix.of (fun i j => ∏ k, g (i k) (j k))

theorem power_apply (g : Matrix I I A) (n : ℕ) (i j : Word I n) :
    power g n i j = ∏ k, g (i k) (j k) := rfl

theorem power_map (g : Matrix I I A) (n : ℕ) (f : A →+* B) :
    power (g.map f) n = (power g n).map f := by
  ext i j
  simp only [power_apply,Matrix.map_apply,map_prod]

theorem power_alg (g : Matrix I I A) (n : ℕ) (f : A →ₐ[K] B) :
    power (g.map f) n = (power g n).map f := power_map g n f.toRingHom

theorem power_one [DecidableEq I] (n : ℕ) :
    power (1 : Matrix I I A) n = 1 := by
  ext i j
  simp only [power_apply,Matrix.one_apply,Fintype.prod_ite_zero,Finset.prod_const_one,
    funext_iff]

variable [Fintype I]

theorem power_mul (g h : Matrix I I A) (n : ℕ) :
    power (g*h) n = power g n * power h n := by
  ext i j
  simp only [power_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (fun k a => g (i k) a * h a (j k))]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

end Nilsson.Recognition

