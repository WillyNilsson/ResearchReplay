module

public import Nilsson.HodgeGram

/-!
# Primitive lifting and its exact obstruction

For a map preserving the two numerical kernels, form the map from the
primitive space of the quotient into the quotient of the upper kernel
by the image of the lower one. Its kernel is the image of the original
primitive space, without any Lefschetz assumption.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

open LinearMap (BilinForm)
open LinearMap Module

structure PrimitiveMap (A D : Type*) [AddCommGroup A] [Module ℚ A]
    [AddCommGroup D] [Module ℚ D] where
  rise : A →ₗ[ℚ] D
  low : Submodule ℚ A
  high : Submodule ℚ D
  compat : low ≤ high.comap rise

namespace PrimitiveMap

variable {A D : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup D] [Module ℚ D]
    (M : PrimitiveMap A D)

abbrev Ph := LinearMap.ker M.rise

def numRise : (A ⧸ M.low) →ₗ[ℚ] (D ⧸ M.high) := M.low.mapQ M.high M.rise M.compat

abbrev Pn := LinearMap.ker M.numRise

/-- Send a homological primitive class to its numerical image. -/
def project : M.Ph →ₗ[ℚ] M.Pn :=
  (M.low.mkQ.comp M.Ph.subtype).codRestrict M.Pn fun x => by
    change M.high.mkQ (M.rise x) = 0
    rw [show M.rise x = 0 from x.property, map_zero]

theorem project_zero (x : M.Ph) : M.project x = 0 ↔ (x : A) ∈ M.low := by
  rw [← Subtype.val_inj]
  exact Submodule.Quotient.mk_eq_zero _

def onKernels : M.low →ₗ[ℚ] M.high :=
  (M.rise.comp M.low.subtype).codRestrict M.high fun x => M.compat x.property

/-- A choice of linear representatives. The obstruction calculation below
proves that the value of the map is independent of this choice. -/
def representative : (A ⧸ M.low) →ₗ[ℚ] A :=
  Classical.choose (M.low.mkQ.exists_rightInverse_of_surjective M.low.range_mkQ)

theorem represents (x : A ⧸ M.low) : M.low.mkQ (M.representative x) = x :=
  LinearMap.congr_fun
    (Classical.choose_spec (M.low.mkQ.exists_rightInverse_of_surjective M.low.range_mkQ)) x

theorem upper_mem (x : M.Pn) (a : A) (ha : M.low.mkQ a = x.val) : M.rise a ∈ M.high := by
  apply (Submodule.Quotient.mk_eq_zero M.high).mp
  change M.numRise (M.low.mkQ a) = 0
  rw [ha]
  exact x.property

def upper : M.Pn →ₗ[ℚ] M.high :=
  (M.rise.comp (M.representative.comp M.Pn.subtype)).codRestrict M.high fun x =>
    M.upper_mem x _ (M.represents _)

/-- The obstruction of the paragraph after Corollary `cor`. -/
def obstruction : M.Pn →ₗ[ℚ] (M.high ⧸ LinearMap.range M.onKernels) :=
  (LinearMap.range M.onKernels).mkQ.comp M.upper

theorem obstruction_apply (x : M.Pn) (a : A) (ha : M.low.mkQ a = x.val) :
    M.obstruction x =
      (LinearMap.range M.onKernels).mkQ ⟨M.rise a, M.upper_mem x a ha⟩ := by
  apply (Submodule.Quotient.eq _).mpr
  have hd : M.representative x.val - a ∈ M.low :=
    (Submodule.Quotient.eq _).mp ((M.represents x.val).trans ha.symm)
  refine ⟨⟨_,hd⟩, ?_⟩
  apply Subtype.ext
  exact map_sub M.rise (M.representative x.val) a

/-- A representative is correctable precisely when its image comes
from a numerically trivial element of the lower space. -/
theorem obstruction_zero_iff (x : M.Pn) (a : A) (ha : M.low.mkQ a = x.val) :
    M.obstruction x = 0 ↔ ∃ z ∈ M.low, M.rise z = M.rise a := by
  rw [M.obstruction_apply x a ha, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, z.property, congrArg Subtype.val hz⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨⟨z,hz⟩, Subtype.ext he⟩

theorem exact_obstruction : LinearMap.ker M.obstruction = LinearMap.range M.project := by
  ext x
  rw [LinearMap.mem_ker, M.obstruction_zero_iff x _ (M.represents x.val)]
  constructor
  · rintro ⟨z,hz,he⟩
    have hp : M.representative x.val - z ∈ M.Ph := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    refine ⟨⟨_,hp⟩, ?_⟩
    apply Subtype.ext
    change M.low.mkQ (M.representative x.val - z) = x.val
    rw [map_sub, M.represents, show M.low.mkQ z = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hz, sub_zero]
  · rintro ⟨y,rfl⟩
    have hd : M.representative (M.project y).val - y.val ∈ M.low :=
      (Submodule.Quotient.eq _).mp (M.represents _)
    refine ⟨_, hd, ?_⟩
    rw [map_sub, show M.rise y.val = 0 from y.property, sub_zero]

theorem surjective_iff :
    Function.Surjective M.project ↔ ∀ a : A, M.rise a ∈ M.high →
      ∃ z ∈ M.low, M.rise z = M.rise a := by
  rw [← LinearMap.range_eq_top, ← M.exact_obstruction]
  constructor
  · intro h a ha
    let x : M.Pn := ⟨M.low.mkQ a, (Submodule.Quotient.mk_eq_zero _).mpr ha⟩
    exact (M.obstruction_zero_iff x a rfl).mp
      (show x ∈ LinearMap.ker M.obstruction by rw [h]; trivial)
  · intro h
    apply top_unique
    intro x _
    exact (M.obstruction_zero_iff x _ (M.represents _)).mpr
      (h _ (M.upper_mem x _ (M.represents _)))

/-- The extra statement in Corollary `cor`. Faithfulness is needed only
on the image of the rising operator. -/
theorem surjective_of_faithful (h : ∀ a, M.rise a ∈ M.high → M.rise a = 0) :
    Function.Surjective M.project :=
  M.surjective_iff.mpr fun a ha => ⟨0, M.low.zero_mem, (map_zero _).trans (h a ha).symm⟩

theorem injective_of_faithful (h : M.low = ⊥) : Function.Injective M.project := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hm := (M.project_zero x).mp hx
  rw [h, Submodule.mem_bot] at hm
  exact Subtype.ext hm

variable (B : BilinForm ℚ (A ⧸ M.low))

/-- The form on numerical primitives, including nonliftable classes. -/
def primitiveForm : BilinForm ℚ M.Pn := B.comp M.Pn.subtype M.Pn.subtype

def imageForm : BilinForm ℚ (LinearMap.range M.project) :=
  (M.primitiveForm B).comp (LinearMap.range M.project).subtype (LinearMap.range M.project).subtype

def quotientForm : BilinForm ℚ (M.Ph ⧸ LinearMap.ker M.project) :=
  (M.imageForm B).comp M.project.quotKerEquivRange.toLinearMap
    M.project.quotKerEquivRange.toLinearMap

theorem quotientForm_mk (x y : M.Ph) :
    M.quotientForm B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      B (M.low.mkQ x.val) (M.low.mkQ y.val) := rfl

variable [FiniteDimensional ℚ (A ⧸ M.low)]

theorem positive_image (hs : B.IsSymm)
    (hp : ∀ x : M.Ph, M.project x ≠ 0 → 0 < M.primitiveForm B (M.project x) (M.project x)) :
    Positive (M := LinearMap.range M.project) (M.imageForm B) := by
  apply Positive.of_rational
  · exact ⟨fun _ _ => hs.eq _ _⟩
  rintro ⟨_,x,rfl⟩ hx
  exact hp x fun he => hx (Subtype.ext he)

theorem positive_quotient (hp : Positive (M := LinearMap.range M.project) (M.imageForm B)) : Positive (M := M.Ph ⧸ LinearMap.ker M.project) (M.quotientForm B) := by
  let : FiniteDimensional ℚ (M.Ph ⧸ LinearMap.ker M.project) :=
    Module.Finite.of_surjective M.project.quotKerEquivRange.symm.toLinearMap
      M.project.quotKerEquivRange.symm.surjective
  apply Positive.of_rational
  · exact ⟨fun _ _ => hp.symmetric.eq _ _⟩
  intro x hx
  exact hp.rational (M.project.quotKerEquivRange x)
    (fun h => hx (M.project.quotKerEquivRange.injective (h.trans (map_zero _).symm)))

theorem positive_all (hp : Positive (M := LinearMap.range M.project) (M.imageForm B)) (hs : B.IsSymm)
    (hlift : Function.Surjective M.project) : Positive (M := M.Pn) (M.primitiveForm B) := by
  apply Positive.of_rational
  · exact ⟨fun _ _ => hs.eq _ _⟩
  intro x hx
  exact hp.rational ⟨x, hlift x⟩ (fun he => hx (congrArg Subtype.val he))

end PrimitiveMap
end Nilsson.Hodge

#print axioms Nilsson.Hodge.PrimitiveMap.exact_obstruction
#print axioms Nilsson.Hodge.PrimitiveMap.surjective_iff
#print axioms Nilsson.Hodge.PrimitiveMap.positive_quotient
