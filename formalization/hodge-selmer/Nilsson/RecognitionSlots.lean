module

public import Nilsson.RecognitionProjection
public import Nilsson.RecognitionPower
public import Mathlib.Algebra.BigOperators.Fin

/-! Coordinate tensors, slot permutations, products and contraction
of the last block of slots using a bilinear form. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I] [DecidableEq I] {m n : ℕ}

def beta (G : Matrix I I K) (n : ℕ) : LinearMap.BilinForm K (Tensor K I n) :=
  Matrix.toBilin' (power G n)

def perm (e : Equiv.Perm (Fin n)) (x : Tensor K I n) : Tensor K I n :=
  fun i => x (i ∘ e)

def join (x : Tensor K I m) (y : Tensor K I n) : Tensor K I (m+n) :=
  fun u => x (fun i => u (Fin.castAdd n i)) * y (fun i => u (Fin.natAdd m i))

def cap (G : Matrix I I K) (v : Tensor K I n) (y : Tensor K I (m+n)) :
    Tensor K I m := fun i =>
  ∑ a, y (Fin.append i a) * (power G n *ᵥ v) a

omit [Fintype I] [DecidableEq I] in
theorem join_apply (x : Tensor K I m) (y : Tensor K I n) (i : Word I m) (a : Word I n) :
    join x y (Fin.append i a) = x i * y a := by
  simp only [join,Fin.append_left,Fin.append_right]

omit [DecidableEq I] in
theorem sum_append (f : Word I (m+n) → K) :
    ∑ k, f k = ∑ i : Word I m, ∑ a : Word I n, f (Fin.append i a) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv m n),Fintype.sum_prod_type]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem power_perm (G : Matrix I I K) (e : Equiv.Perm (Fin n)) (i j : Word I n) :
    power G n (i ∘ e) (j ∘ e) = power G n i j :=
  Equiv.prod_comp e (fun k => G (i k) (j k))

omit [DecidableEq I] in
theorem sum_perm (e : Equiv.Perm (Fin n)) (f : Word I n → K) :
    ∑ i, f (i ∘ e) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl I)) f

theorem beta_perm (G : Matrix I I K) (e : Equiv.Perm (Fin n)) (x y : Tensor K I n) :
    beta G n (perm e.symm y) x = beta G n y (perm e x) := by
  rw [beta,Matrix.toBilin'_apply,Matrix.toBilin'_apply]
  rw [← sum_perm e]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← sum_perm e]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [perm,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,power_perm]

end Nilsson.Recognition

