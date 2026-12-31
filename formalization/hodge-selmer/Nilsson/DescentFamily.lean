module

public import Nilsson.DescentPencil
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The matrix of a simultaneous collection of operator evaluations,
computed over the base and over an arbitrary field extension. -/
@[expose] public section
noncomputable section
namespace Nilsson.Descent
open Module LinearMap
open scoped TensorProduct

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {A B I N M : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
  [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
  (f : A → N →ₗ[K] M) (b : Basis B K N) (d : Basis I K M)

def coeff (a : A) (j : B) (i : I) := d.repr (f a (b j)) i

def tested (x : N) (y : I → A → K) (j : I) := ∑ a, y j a • f a x

omit [Fintype I] [DecidableEq I] in
theorem base_matrix (t : B → K) (c : I → A → K) :
    d.toMatrix (tested f (∑ j, t j • b j) c) =
      pencil (coeff f b d) (RingHom.id K) t c := by
  ext i j
  rw [Basis.toMatrix_apply,← Basis.coord_apply]
  simp only [tested,map_sum,map_smul,smul_eq_mul,pencil,Matrix.of_apply,RingHom.id_apply,
    Basis.coord_apply,coeff]

omit [Fintype I] [DecidableEq I] in
theorem extension_matrix (t : B → E) (c : I → A → E) :
    (d.baseChange E).toMatrix (tested (fun a => (f a).baseChange E)
      (∑ j, t j • (b.baseChange E) j) c) =
      pencil (coeff f b d) (algebraMap K E) t c := by
  ext i j
  rw [Basis.toMatrix_apply,← Basis.coord_apply]
  simp only [tested,map_sum,map_smul,smul_eq_mul,pencil,Matrix.of_apply,
    Basis.baseChange_apply,LinearMap.baseChange_tmul,Basis.coord_apply,
    Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one,coeff]

end Nilsson.Descent
