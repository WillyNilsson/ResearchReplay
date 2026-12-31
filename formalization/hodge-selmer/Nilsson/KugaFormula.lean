module

public import Nilsson.KugaDual

/-! The dual-basis formula used in Corollary cor:oneclass. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
variable {I : Type*} [Fintype I] (b : Basis I K T)

/-- The basis dual to b for the normalized quadratic pairing. -/
def qdual (i : I) := (2 : K) • recip Q hn b i

omit [CharZero K] [Fintype I] in
theorem qdual_spec [DecidableEq I] (i j : I) :
    Q.polarBilin (qdual Q hn b i) (b j) = if i = j then 2 else 0 := by
  unfold qdual
  rw [map_smul,LinearMap.smul_apply,dual_apply,b.repr_self,Finsupp.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h,Ne.symm h]

omit [Fintype I] in
theorem test_coord (X : End K C) (i : I) :
    (finrank K C : K) * b.repr (coord Q hn X) i =
      trace K C (X * left Q (qdual Q hn b i)) := by
  have he : pair Q (coord Q hn X) (recip Q hn b i) =
      trace K C (X * left Q (recip Q hn b i)) :=
    LinearMap.congr_fun (project_test Q hn X) (recip Q hn b i)
  rw [← dual_apply Q hn b,polar_swap,← trace_pair,he]
  unfold qdual
  rw [map_smul,mul_smul_comm,map_smul,smul_eq_mul]

theorem formula (X : End K C) :
    projector Q hn X = (finrank K C : K)⁻¹ •
      ∑ i, trace K C (X * left Q (qdual Q hn b i)) • left Q (b i) := by
  have e := congrArg (left Q) (b.sum_repr (coord Q hn X))
  rw [map_sum] at e
  simp only [map_smul] at e
  simp only [← test_coord,mul_smul,← Finset.smul_sum,e,inv_smul_smul₀ (size_ne_zero Q)]
  rfl

end Nilsson.Kuga
