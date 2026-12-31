module

public import Nilsson.FiniteCycleLie
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Generation of the entire classical Lie algebra by the D operators -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module Finset

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]

namespace Pairing

variable (P : Pairing K E) {I : Type*} [Fintype I]

def Skew (A : End K E) : Prop := ∀ v w, P.B (A v) w = - P.B v (A w)

omit [CharZero K] in
theorem adjoint_frame (nondeg : Function.Injective P.B) (u v : I → E)
    (basis : ∀ x, ∑ i, P.B (v i) x • u i = x) (x : E) :
    ∑ i, (P.ε * P.B (u i) x) • v i = x := by
  apply nondeg
  apply LinearMap.ext
  intro y
  have he := congrArg (fun z => P.B z x) (basis y)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at he ⊢
  rw [P.swap x y,← he,mul_sum]
  exact sum_congr rfl fun i _ => by ring

omit [CharZero K] in
theorem decompose (nondeg : Function.Injective P.B) (u v : I → E)
    (basis : ∀ x, ∑ i, P.B (v i) x • u i = x)
    (A : End K E) (h : P.Skew A) : ∑ i, P.D (A (u i)) (v i) = (2:K) • A := by
  apply LinearMap.ext
  intro x
  have he := congrArg A (basis x)
  simp only [map_sum,map_smul] at he
  unfold Skew at h
  simp only [LinearMap.sum_apply,P.apply,h,mul_neg,neg_smul,sub_neg_eq_add,
    sum_add_distrib,LinearMap.smul_apply]
  rw [he,P.adjoint_frame nondeg u v basis,show (2:K) = 1+1 by norm_num,
    add_smul,one_smul]

end Pairing

namespace ClassicalData

variable [FiniteDimensional K E] {P : Pairing K E} {V : Submodule K E}
    {G H : Subgroup (E ≃ₗ[K] E)} {L : Submodule K (End K E)} (A : ClassicalData P V G H L)

include A in
theorem all_skew (size : finrank K E < 2 * finrank K V)
    (nondeg : Function.Injective P.B) (T : End K E) (h : P.Skew T) : T ∈ L := by
  have hs : Function.Surjective P.B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq.symm)).mp
      nondeg
  let b := Module.finBasis K E
  choose v hv using fun i => hs (b.coord i)
  have he (x : E) : ∑ i, P.B (v i) x • b i = x := by
    simp_rw [hv]
    exact b.sum_repr x
  have hh : ∑ i, P.D (T (b i)) (v i) ∈ L := L.sum_mem (fun i _ => A.lie size _ _)
  rw [P.decompose nondeg b v he T h] at hh
  exact (L.smul_mem_iff (show (2:K) ≠ 0 by norm_num)).mp hh

end ClassicalData
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Pairing.decompose
#print axioms Nilsson.FiniteCycle.ClassicalData.all_skew
