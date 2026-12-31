module

public import Nilsson.DescentOrbit
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Extension of two intersected subspaces and control of dimension.
In particular the cyclic module may be intersected with any prescribed
rational alternating subspace before specializing. -/
@[expose] public section
noncomputable section
namespace Nilsson.Descent
open Module LinearMap
open scoped TensorProduct

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {M : Type*} [AddCommGroup M] [Module K M]

variable (E) (S T : Submodule K M)

theorem sub_inj : Function.Injective (S.subtype.baseChange E) := by
  obtain ⟨p,hp⟩ := LinearMap.exists_extend (LinearMap.id : S →ₗ[K] S)
  have he : (p.baseChange E).comp (S.subtype.baseChange E) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,hp,LinearMap.baseChange_id]
  exact Function.LeftInverse.injective (f := S.subtype.baseChange E) (g := p.baseChange E)
    (fun x => LinearMap.congr_fun he x)

theorem dim_extend : finrank E (S.baseChange E) = finrank K S := by
  rw [Submodule.baseChange,LinearMap.finrank_range_of_inj (sub_inj E S)]
  rw [Module.finrank_baseChange]

theorem meet_extend [FiniteDimensional K M] :
    (S ⊓ T).baseChange E = S.baseChange E ⊓ T.baseChange E := by
  let : FiniteDimensional E (E ⊗[K] M) :=
    Module.Finite.of_basis ((Module.finBasis K M).baseChange E)
  apply Submodule.eq_of_le_of_finrank_le
  · exact le_inf (Submodule.baseChange_mono E inf_le_left)
      (Submodule.baseChange_mono E inf_le_right)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (S.baseChange E) (T.baseChange E)
  rw [← Submodule.baseChange_sup,dim_extend,dim_extend,dim_extend] at h
  have he := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [dim_extend]
  exact (Nat.add_left_cancel (h.trans he.symm)).le

end Nilsson.Descent
