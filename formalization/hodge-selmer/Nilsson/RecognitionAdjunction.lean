module

public import Nilsson.RecognitionSlots
public import Nilsson.RecognitionMoments

/-! Block contraction is adjoint to tensor insertion. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I] [DecidableEq I] {m n : ℕ}

omit [DecidableEq I] in
theorem act_join (G : Matrix I I K) (x : Tensor K I m) (y : Tensor K I n)
    (i : Word I m) (a : Word I n) :
    (power G (m+n) *ᵥ join x y) (Fin.append i a) =
      (power G m *ᵥ x) i * (power G n *ᵥ y) a := by
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row_apply]
  rw [sum_append,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [entry_append,join_apply,mul_mul_mul_comm]

theorem beta_join (G : Matrix I I K) (v : Tensor K I n) (x : Tensor K I m)
    (y : Tensor K I (m+n)) : beta G (m+n) y (join x v) = beta G m (cap G v y) x := by
  simp only [beta,Matrix.toBilin'_apply',dotProduct]
  rw [sum_append]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [cap,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [act_join,mul_comm ((power G m *ᵥ x) i),mul_assoc]

omit [Fintype I] in
theorem join_single (v : Tensor K I n) (j : Word I m) (k : Word I m) (b : Word I n) :
    join (Pi.single j (1:K)) v (Fin.append k b) = if k = j then v b else 0 := by
  rw [join_apply,Pi.single_apply,ite_mul,one_mul,zero_mul]

theorem mulVec_join_single (P : Matrix (Word I (m+n)) (Word I (m+n)) K)
    (v : Tensor K I n) (i j : Word I m) (a : Word I n) :
    (P *ᵥ join (Pi.single j (1:K)) v) (Fin.append i a) =
      ∑ b, P (Fin.append i a) (Fin.append j b) * v b := by
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row_apply]
  rw [sum_append,Finset.sum_comm]
  simp only [join_single,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Nilsson.Recognition

