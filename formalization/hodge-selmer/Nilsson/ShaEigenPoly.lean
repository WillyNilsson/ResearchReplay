module

public import Nilsson.ShaEigenField

/-! Spectral projection at a simple root over a commutative ring.
Only the numerator of the projection is used, avoiding division. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil
open Matrix Polynomial

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι R) (t : R)

theorem power_act (z : ι → R) (hz : T *ᵥ z = t • z) (n : ℕ) :
    (T ^ n) *ᵥ z = t ^ n • z := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mulVec,one_smul]
  | succ n ih =>
    rw [pow_succ,pow_succ,← mulVec_mulVec,hz,mulVec_smul,ih,smul_smul,mul_comm]

theorem poly_act (z : ι → R) (hz : T *ᵥ z = t • z) (q : R[X]) :
    aeval T q *ᵥ z = q.eval t • z := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,add_mulVec,hp,hq,eval_add,add_smul]
  | monomial n a =>
    rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      smul_mulVec,power_act T t z hz,smul_smul,eval_monomial]

theorem poly_adjoint (G : Matrix ι ι R) (hG : Tᵀ * G = G * T) (q : R[X]) :
    (aeval T q)ᵀ * G = G * aeval T q := by
  have he (n : ℕ) : (T ^ n)ᵀ * G = G * T ^ n := by
    induction n with
    | zero => rw [pow_zero,transpose_one,one_mul,mul_one]
    | succ n ih =>
      rw [pow_succ,transpose_mul,Matrix.mul_assoc,ih,← Matrix.mul_assoc,hG,
        Matrix.mul_assoc,← pow_succ',pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,transpose_add,add_mul,hp,hq,mul_add]
  | monomial n a =>
    rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      transpose_smul,smul_mul_assoc,he,mul_smul_comm]

theorem poly_map (φ : R →+* S) (q : R[X]) :
    (aeval T q).map φ = aeval (T.map φ) (q.map φ) := by
  have h : (algebraMap S (Matrix ι ι S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix ι ι R)) := by
    ext x i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_eq_diagonal,h]
  exact map_aeval_eq_aeval_map h q T

theorem projection (ht : T.charpoly.IsRoot t) :
    ∃ q : R[X], q.eval t = T.charpoly.derivative.eval t ∧
      ∀ y, T *ᵥ (aeval T q *ᵥ y) = t • (aeval T q *ᵥ y) := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ht
  refine ⟨q,?_,fun y => ?_⟩
  · rw [hq]
    simp
  have hc := Matrix.aeval_self_charpoly T
  rw [hq,map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at hc
  rw [mulVec_mulVec,hc,smul_mulVec]

end Nilsson.ShaBase.Pencil
end
