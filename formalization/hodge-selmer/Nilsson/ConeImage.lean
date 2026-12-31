module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Ring

/-! Symmetric rank at most one as a cone of scaled outer products. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype ι]

abbrev Points (k ι : Type*) [Field k] [Fintype ι] :=
  {A : Matrix ι ι k // A.IsSymm ∧ A.rank ≤ 1}

abbrev Parameters (k ι : Type*) [Field k] := kˣ × (ι → k)

def matrix (u : Parameters k ι) : Matrix ι ι k := (u.1 : k) • vecMulVec u.2 u.2

def point (u : Parameters k ι) : Points k ι := by
  refine ⟨matrix u,?_,?_⟩
  · rw [matrix,Matrix.IsSymm,transpose_smul,transpose_vecMulVec]
  rw [matrix,← smul_vecMulVec]
  exact rank_vecMulVec_le _ _

omit [Fintype ι] in
theorem entry (u : Parameters k ι) (i j : ι) :
    matrix u i j = (u.1 : k) * (u.2 i * u.2 j) := rfl

theorem outer (A : Matrix ι ι k) (h : A.rank ≤ 1) :
    ∃ v w : ι → k, ∀ i j, A i j = v i * w j := by
  rw [rank_eq_finrank_span_cols] at h
  obtain ⟨u,hu⟩ := finrank_le_one_iff.mp h
  let c (j : ι) : Submodule.span k (Set.range A.col) :=
    ⟨A.col j,Submodule.subset_span (Set.mem_range_self _)⟩
  choose w hw using fun j => hu (c j)
  refine ⟨u.val,w,fun i j => ?_⟩
  rw [mul_comm]
  exact congrFun (congrArg Subtype.val (hw j).symm) i

theorem onto : Function.Surjective (point (k := k) (ι := ι)) := by
  rintro ⟨A,hs,hr⟩
  obtain ⟨v,w,h⟩ := outer A hr
  by_cases hn : A = 0
  · refine ⟨(1,0),Subtype.ext ?_⟩
    change matrix _ = A
    simp [matrix,hn]
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! hz
    exact hn (Matrix.ext hz)
  rw [h] at hij
  obtain ⟨hv,hw⟩ := mul_ne_zero_iff.mp hij
  have he (r : ι) : v i * w r = v r * w i := by
    rw [← h,← h,← Matrix.transpose_apply A i r,hs.eq]
  have hi : w i ≠ 0 := right_ne_zero_of_mul (he j ▸ hij : v j * w i ≠ 0)
  let t := Units.mk0 _ (div_ne_zero hi hv)
  refine ⟨(t,v),Subtype.ext (Matrix.ext fun r s => ?_)⟩
  change w i / v i * (v r * v s) = A r s
  rw [h,div_mul_eq_mul_div,div_eq_iff hv]
  calc
    _ = v r * (v s * w i) := by ring
    _ = _ := by rw [← he]; ring

end Nilsson.Cone
end
