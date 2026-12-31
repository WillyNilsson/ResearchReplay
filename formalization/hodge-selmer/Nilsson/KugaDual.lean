module

public import Nilsson.KugaNatural

/-! Dual bases for the polar form. This file uses the unnormalized
polar form, so the trace pairing scales it by dim(C)/2. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
variable {I : Type*} [Fintype I] (b : Basis I K T)

def polarEquiv : T ≃ₗ[K] Dual K T :=
  LinearEquiv.ofInjectiveOfFinrankEq Q.polarBilin hn Subspace.dual_finrank_eq.symm

def recip (i : I) := (polarEquiv Q hn).symm (b.coord i)

omit [FiniteDimensional K T] [CharZero K] in
theorem polar_swap (x y : T) : Q.polarBilin x y = Q.polarBilin y x :=
  QuadraticMap.polar_comm _ _ _

omit [FiniteDimensional K T] [CharZero K] in
theorem polar_map (g : T ≃ₗ[K] T) (hg : ∀ t, Q (g t) = Q t) (x y : T) :
    Q.polarBilin (g x) (g y) = Q.polarBilin x y := by
  rw [Q.polarBilin_apply_apply,Q.polarBilin_apply_apply]
  simp only [QuadraticMap.polar,← map_add,hg]

omit [CharZero K] [Fintype I] in
theorem dual_apply (x : T) (i : I) :
    Q.polarBilin (recip Q hn b i) x = b.repr x i :=
  LinearMap.congr_fun ((polarEquiv Q hn).apply_symm_apply (b.coord i)) x

omit [CharZero K] in
theorem sum_dual (x : T) :
    ∑ i, Q.polarBilin (recip Q hn b i) x • b i = x := by
  simp only [dual_apply,b.sum_repr]

omit [CharZero K] in
theorem dual_sum (x : T) :
    ∑ i, Q.polarBilin (b i) x • recip Q hn b i = x := by
  apply hn
  ext t
  rw [map_sum,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,dual_apply,smul_eq_mul]
  calc
    _ = ∑ i, b.repr t i * Q.polarBilin x (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm,polar_swap]
    _ = Q.polarBilin x (∑ i, b.repr t i • b i) := by
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = Q.polarBilin x t := by rw [b.sum_repr]

end Nilsson.Kuga
