module

public import Nilsson.DescentFamily

/-! A cyclic vector for an arbitrary finite family of operators
descends to the infinite ground field. -/
@[expose] public section
noncomputable section
namespace Nilsson.Descent
open Module LinearMap
open scoped TensorProduct

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {A B I N M : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
  [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
  (f : A → N →ₗ[K] M) (b : Basis B K N) (d : Basis I K M)

def Spans (x : N) : Prop := Submodule.span K (Set.range (fun a => f a x)) = ⊤

omit [Fintype I] [DecidableEq I] in
theorem tested_mem (x : N) (c : I → A → K) (j : I) :
    tested f x c j ∈ Submodule.span K (Set.range (fun a => f a x)) := by
  apply Submodule.sum_mem
  intro a _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

theorem spans_of_det (x : N) (c : I → A → K) (h : d.det (tested f x c) ≠ 0) : Spans f x := by
  have he := (d.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)).2
  apply top_unique
  rw [← he]
  exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact tested_mem f x c j)

omit [Fintype I] [DecidableEq I] in
theorem witnesses (x : N) (h : Spans f x) :
    ∃ c : I → A → K, tested f x c = d := by
  have hs (j : I) : d j ∈ Submodule.span K (Set.range (fun a => f a x)) := by
    rw [show Submodule.span K _ = ⊤ from h]
    trivial
  have he (j : I) : ∃ c : A → K, ∑ a, c a • f a x = d j :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (hs j)
  choose c hc using he
  exact ⟨c,funext hc⟩

include b d in
theorem specialize_orbit [Infinite K] (x : E ⊗[K] N)
    (h : Spans (fun a => (f a).baseChange E) x) :
    ∃ y : N, Spans f y := by
  obtain ⟨c,hc⟩ := witnesses _ (d.baseChange E) _ h
  have he : (pencil (coeff f b d) (algebraMap K E) (fun j => (b.baseChange E).repr x j) c).det
      ≠ 0 := by
    rw [← extension_matrix,Basis.sum_repr,hc,← Basis.det_apply,Basis.det_self]
    exact one_ne_zero
  obtain ⟨t,c',hc'⟩ := pencil_descent _ _ _ he
  refine ⟨_,spans_of_det f d (∑ j, t j • b j) c' ?_⟩
  rwa [Basis.det_apply,base_matrix]

theorem descend [Infinite K] [FiniteDimensional K N] [FiniteDimensional K M]
    (x : E ⊗[K] N) (h : Spans (fun a => (f a).baseChange E) x) :
    ∃ y : N, Spans f y :=
  specialize_orbit f (finBasis K N) (finBasis K M) x h

end Nilsson.Descent
