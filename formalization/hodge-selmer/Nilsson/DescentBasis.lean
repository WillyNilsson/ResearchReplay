module

public import Nilsson.DescentAlgebra

/-! A basis of the rational algebra suffices both before and after scalar
extension. No assumption on simultaneous diagonalization is needed. -/
@[expose] public section
noncomputable section
namespace Nilsson.Descent
open Module LinearMap
open scoped TensorProduct

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable (A : Subalgebra K (End K M))

variable {I : Type*} (b : Basis I K A)

theorem orbit_basis (x : M) :
    orbit A x = Submodule.span K (Set.range (fun i => (b i).val x)) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨a,rfl⟩ := (mem_orbit A _ _).mp hy
    clear hy
    have ha : a ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem a h => obtain ⟨i,rfl⟩ := h; exact Submodule.subset_span ⟨i,rfl⟩
    | zero => change (0 : End K M) x ∈ _; rw [LinearMap.zero_apply]; exact zero_mem _
    | add a c _ _ ha hc =>
      change (a.val + c.val) x ∈ _
      rw [LinearMap.add_apply]
      exact add_mem ha hc
    | smul s a _ h =>
      change (s • a.val) x ∈ _
      rw [LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ h
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mem_orbit A _ _).mpr ⟨b i,rfl⟩

theorem extended_basis (x : E ⊗[K] M) :
    extended A x = Submodule.span E (Set.range (fun i => (b i).val.baseChange E x)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have ha : a ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem a h => obtain ⟨i,rfl⟩ := h; exact Submodule.subset_span ⟨i,rfl⟩
    | zero =>
      change (0 : End K M).baseChange E x ∈ _
      rw [LinearMap.baseChange_zero,LinearMap.zero_apply]
      exact zero_mem _
    | add a c _ _ ha hc =>
      change (a.val + c.val).baseChange E x ∈ _
      rw [LinearMap.baseChange_add,LinearMap.add_apply]
      exact add_mem ha hc
    | smul s a _ h =>
      change (s • a.val).baseChange E x ∈ _
      rw [LinearMap.baseChange_smul,LinearMap.smul_apply,← IsScalarTower.algebraMap_smul E s]
      exact Submodule.smul_mem _ _ h
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_extended A (b i) x

end Nilsson.Descent
