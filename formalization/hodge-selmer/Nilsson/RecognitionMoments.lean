module

public import Nilsson.RecognitionEnumerate
public import Mathlib.Algebra.BigOperators.Fin

/-! Polynomial averaging of the tensor equations. Compatibility of the
moments with inserting a specified tensor annihilates each equation
even when multiplied by an arbitrary monomial. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix MvPolynomial

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I]
variable (D : Family K I)
variable (P : System K I) (hs : Symmetric P)

def Inserts : Prop :=
  ∀ m n, ∀ v ∈ D n, ∀ i j : Word I m, ∀ a : Word I n,
    ∑ b, P (m+n) (Fin.append i a) (Fin.append j b) * v b = P m i j * v a

omit [Fintype I] in
theorem entry_append (g : Matrix I I A) {m n : ℕ} (i j : Word I m) (a b : Word I n) :
    power g (m+n) (Fin.append i a) (Fin.append j b) = power g m i j * power g n a b := by
  rw [power_apply,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

theorem avg_scalar (p : Poly K I) (r : K) :
    average P hs (p * algebraMap K (Poly K I) r) = average P hs p * r := by
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem avg_append {m n : ℕ} (i j : Word I m) (a b : Word I n) (r : K) :
    average P hs (power generic m i j * (power generic n a b * algebraMap K (Poly K I) r)) =
      P (m+n) (Fin.append i a) (Fin.append j b) * r := by
  rw [← mul_assoc,← entry_append,avg_scalar,average_entry]

theorem defect_sum {n : ℕ} (v : Tensor K I n) (a : Word I n) :
    defect v a = (∑ b, power generic n a b * algebraMap K (Poly K I) (v b)) -
      algebraMap K (Poly K I) (v a) := by
  simp only [defect,displacement,Pi.sub_apply,Matrix.mulVec_apply,dotProduct,
    base,Function.comp_apply,Matrix.row_apply]

theorem avg_insert (hp : Inserts D P) {m n : ℕ} (v : Tensor K I n) (hv : v ∈ D n)
    (i j : Word I m) (a : Word I n) :
    average P hs (power generic m i j * defect v a) = 0 := by
  rw [defect_sum,mul_sub,map_sub,avg_scalar,average_entry,Finset.mul_sum,map_sum]
  simp only [avg_append]
  exact sub_eq_zero.mpr (hp m n v hv i j a)

theorem avg_relation (hp : Inserts D P) (p : Poly K I) (he : p ∈ equations D)
    (q : Poly K I) : average P hs (q * p) = 0 := by
  have hc : (average P hs).comp (LinearMap.mulRight K p) = 0 := by
    apply (basisMonomials (I × I) K).ext
    intro d
    obtain ⟨m,i,j,rfl⟩ := enumerate d
    obtain ⟨n,v,hv,a,rfl⟩ := he
    rw [← generic_entry]
    exact avg_insert D P hs hp v hv i j a
  exact LinearMap.congr_fun hc q

end Nilsson.Recognition

