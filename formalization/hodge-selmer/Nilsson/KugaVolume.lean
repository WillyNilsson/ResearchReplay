module

public import Nilsson.KugaWedge

/-! A decomposable volume is fixed exactly by the ambient transformations
inducing a determinant-one endomorphism of its subspace. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open Module LinearMap ExteriorAlgebra

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T] {n : ℕ}

variable (S : Submodule K T) (b : Basis (Fin n) K S)

def Oriented (g : T ≃ₗ[K] T) : Prop :=
  ∃ h : ∀ x ∈ S, g x ∈ S, LinearMap.det (g.toLinearMap.restrict h) = 1

def volume : ExteriorAlgebra K T := ιMulti K n (S.subtype ∘ b)

theorem volume_ne_zero : volume S b ≠ 0 :=
  wedge_ne_zero (b.linearIndependent.map' S.subtype (Submodule.ker_subtype _))

theorem volume_annihilator (t : T) : ι K t * volume S b = 0 ↔ t ∈ S := by
  unfold volume
  rw [wedge_annihilator (b.linearIndependent.map' S.subtype (Submodule.ker_subtype _)),
    Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

variable (g : T ≃ₗ[K] T)

theorem volume_stable (h : ExteriorAlgebra.map g.toLinearMap (volume S b) = volume S b) :
    ∀ x ∈ S, g x ∈ S := by
  intro x hx
  have he := congrArg (ExteriorAlgebra.map g.toLinearMap)
    ((volume_annihilator S b x).mpr hx)
  rw [map_mul,ExteriorAlgebra.map_apply_ι,h,map_zero] at he
  exact (volume_annihilator S b _).mp he

theorem volume_transform (h : ∀ x ∈ S, g x ∈ S) :
    ExteriorAlgebra.map g.toLinearMap (volume S b) =
      LinearMap.det (g.toLinearMap.restrict h) • volume S b := by
  unfold volume
  rw [wedge_transport]
  exact top_alternating ((ιMulti K n).compLinearMap S.subtype) b (g.toLinearMap.restrict h)

theorem volume_iff :
    ExteriorAlgebra.map g.toLinearMap (volume S b) = volume S b ↔ Oriented S g := by
  constructor
  · intro h
    have hs := volume_stable S b g h
    refine ⟨hs,?_⟩
    apply smul_left_injective K (volume_ne_zero S b)
    dsimp only
    rw [← volume_transform,one_smul,h]
  · rintro ⟨hs,he⟩
    rw [volume_transform S b g hs,he,one_smul]

end Nilsson.Kuga
