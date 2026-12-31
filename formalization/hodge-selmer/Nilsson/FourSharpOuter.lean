module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.NormNum

/-!
# An orientation-reversing orthogonal map acts by an outer automorphism

The centralizer calculation uses only coordinate rotations. Thus an
inner implementation by a special orthogonal matrix would differ by
a scalar, whose square is one. Its determinant in even dimension
would be one.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Reflection

open Finset Matrix
open scoped Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def rotation (K : Type*) [Field K] (i j : I) := single i j (1:K) - single j i (1:K)

theorem scalar (hc : 3 ≤ Fintype.card I) (C : Matrix I I K)
    (comm : ∀ i j, C * rotation K i j = rotation K i j * C) :
    ∃ c : K, C = c • (1 : Matrix I I K) := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  refine ⟨C o o,?_⟩
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    by_cases e : i = o
    · rw [e]
    have hh := congrArg (fun A : Matrix I I K => A i o) (comm i o)
    simpa [rotation,mul_sub,sub_mul,e,Ne.symm e] using hh
  have ha : #{i,j} < Fintype.card I := by
    have hh := card_insert_le i ({j} : Finset I)
    rw [card_singleton] at hh
    omega
  obtain ⟨k,_,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show #{i,j} < (univ : Finset I).card by rw [card_univ]; exact ha)
  simp only [mem_insert,mem_singleton,not_or] at hn
  have hh := congrArg (fun A : Matrix I I K => A i k) (comm j k)
  rw [Matrix.smul_apply,Matrix.one_apply_ne h,smul_zero]
  simpa [rotation,mul_sub,sub_mul,h,hn.2,Ne.symm hn.1] using hh

theorem central_det (hc : 3 ≤ Fintype.card I) (he : Even (Fintype.card I))
    (C : Matrix I I K) (orth : Cᵀ * C = 1)
    (comm : ∀ i j, C * rotation K i j = rotation K i j * C) :
    C.det = 1 := by
  obtain ⟨c,rfl⟩ := scalar hc C comm
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  rw [transpose_smul,transpose_one,smul_mul_assoc,one_mul,smul_smul] at orth
  have hh := congrArg (fun A : Matrix I I K => A o o) orth
  have hh' : c*c = 1 := by simpa using hh
  obtain ⟨k,hk⟩ := he
  rw [det_smul,det_one,mul_one,hk,← two_mul,pow_mul,sq,hh',one_pow]

theorem outer [CharZero K] (hc : 3 ≤ Fintype.card I) (he : Even (Fintype.card I))
    (R : Matrix I I K) (orth : Rᵀ * R = 1) (reverse : R.det = -1) :
    ¬ ∃ S : Matrix I I K, Sᵀ * S = 1 ∧ S * Sᵀ = 1 ∧ S.det = 1 ∧
      ∀ i j, R * rotation K i j * Rᵀ = S * rotation K i j * Sᵀ := by
  rintro ⟨S,hs,hs',hd,h⟩
  have ho : (Sᵀ*R)ᵀ * (Sᵀ*R) = 1 := by
    rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc S,hs',one_mul,orth]
  have hw (i j : I) : (Sᵀ*R) * rotation K i j = rotation K i j * (Sᵀ*R) := by
    have hh := congrArg (fun M => Sᵀ * M * R) (h i j)
    simp only [mul_assoc,orth,mul_one] at hh
    rw [← mul_assoc Sᵀ S,hs,one_mul] at hh
    rw [mul_assoc]
    exact hh
  have hdet := central_det hc he _ ho hw
  rw [det_mul,det_transpose,hd,reverse,one_mul] at hdet
  exact (by norm_num : (-1:K) ≠ 1) hdet

end Nilsson.FourSharp.Reflection

#print axioms Nilsson.FourSharp.Reflection.scalar
#print axioms Nilsson.FourSharp.Reflection.central_det
#print axioms Nilsson.FourSharp.Reflection.outer
