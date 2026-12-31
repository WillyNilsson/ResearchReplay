module

public import Nilsson.DescentBasis

/-! A cyclicity test on a prescribed rational subspace. Restrict
the domain to the intersection and the codomain to the orbit. -/
@[expose] public section
noncomputable section
namespace Nilsson.Descent
open Module LinearMap
open scoped TensorProduct

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable (A : Subalgebra K (End K M))
variable (x : M) (S : Submodule K M)
local notation "R" => orbit A x
local notation "N" => (orbit A x ⊓ S : Submodule K M)

def restrict (a : A) : N →ₗ[K] R :=
  (a.val.comp (N).subtype).codRestrict R (fun y => orbit_stable A x a y.property.1)

theorem restrict_comp (a : A) :
    (R).subtype.comp (restrict A x S a) = a.val.comp (N).subtype := rfl

theorem restrict_extend (a : A) (z : E ⊗[K] N) :
    (R).subtype.baseChange E ((restrict A x S a).baseChange E z) =
      a.val.baseChange E ((N).subtype.baseChange E z) := by
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,restrict_comp,
    LinearMap.baseChange_comp,LinearMap.comp_apply]

variable {I : Type*} (b : Basis I K A)

theorem spans_iff (y : N) :
    Spans (fun i => restrict A x S (b i)) y ↔ orbit A y.val = R := by
  unfold Spans
  rw [← (Submodule.map_injective_of_injective (Submodule.subtype_injective R)).eq_iff,
    Submodule.map_top,Submodule.range_subtype,Submodule.map_span,← Set.range_comp,
    orbit_basis A b y.val]
  rfl

theorem spans_extension (z : E ⊗[K] N) :
    Spans (fun i => (restrict A x S (b i)).baseChange E) z ↔
      extended A ((N).subtype.baseChange E z) = (R).baseChange E := by
  unfold Spans
  rw [← (Submodule.map_injective_of_injective (sub_inj E R)).eq_iff,
    Submodule.map_top,Submodule.map_span,← Set.range_comp,extended_basis A b]
  simp only [Function.comp_def,restrict_extend]
  rfl

end Nilsson.Descent

