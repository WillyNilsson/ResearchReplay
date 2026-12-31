module

public import Nilsson.Distribution

/-! The exact sequence without a rigidity assumption. -/
@[expose] public section
noncomputable section
namespace Nilsson.Defect
open Module LinearMap

variable {k V A W : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
  [AddCommGroup W] [Module k W]

/-- A chosen splitting, with prescribed first component. -/
def split (f : V →ₗ[k] W) (h : Function.Surjective f) : V ≃ₗ[k] W × ker f :=
  let r := (f.exists_rightInverse_of_surjective (range_eq_top.mpr h)).choose
  have hr : ∀ w, f (r w) = w := fun w =>
    DFunLike.congr_fun (f.exists_rightInverse_of_surjective (range_eq_top.mpr h)).choose_spec w
  { toFun := fun x => ⟨f x, x - r (f x), mem_ker.mpr (by rw [map_sub,hr,sub_self])⟩
    invFun := fun z => z.2.val + r z.1
    left_inv := fun _ => sub_add_cancel _ _
    right_inv := by
      rintro ⟨w,z⟩
      have he : f z.val = 0 := mem_ker.mp z.property
      apply Prod.ext
      · simp [he,hr]
      · apply Subtype.ext
        simp [he,hr]
    map_add' := by
      intro x y
      apply Prod.ext (map_add f _ _)
      apply Subtype.ext
      simp only [map_add]
      exact add_sub_add_comm _ _ _ _
    map_smul' := by
      intro a x
      apply Prod.ext (map_smul f _ _)
      apply Subtype.ext
      simp [smul_sub] }

variable (p : V →ₗ[k] A) (T : V →ₗ[k] W) (U : A →ₗ[k] W)

abbrev common := ker p ⊓ ker T

/-- Identify the kernel of the quotient projection with the common kernel. -/
def projectionKernel : ker (kernelProjection p T U) ≃ₗ[k] common p T where
  toFun x := by
    have e : x.val.val ∈ ker p := (Submodule.Quotient.mk_eq_zero _).mp
      (congrArg Subtype.val (mem_ker.mp x.property))
    have hx := mem_ker.mp x.val.property
    rw [LinearMap.add_apply,comp_apply,mem_ker.mp e,map_zero,add_zero] at hx
    exact ⟨x.val.val,e,mem_ker.mpr hx⟩
  invFun x := ⟨⟨x.val,mem_ker.mpr (by
    rw [LinearMap.add_apply,comp_apply,mem_ker.mp x.2.1,mem_ker.mp x.2.2,map_zero,add_zero])⟩,
    mem_ker.mpr (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr x.2.1))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The extension splits over any field. Only its first coordinate is canonical. -/
def kernelSplit : ker (T + U.comp p) ≃ₗ[k] ker (induced p T U) × common p T :=
  (split (kernelProjection p T U) (kernelProjection_surjective p T U)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl _ _) (projectionKernel p T U))

theorem kernelSplit_fst (x : ker (T + U.comp p)) :
    (kernelSplit p T U x).1 = kernelProjection p T U x := rfl

section Rank
variable [FiniteDimensional k V]

theorem forced_dim :
    finrank k (forced p T) + finrank k (common p T) = finrank k (ker p) := by
  have h := (T.comp (ker p).subtype).finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq (ker p) (ker (T.comp (ker p).subtype)),
    ker_comp,Submodule.map_comap_eq,range_comp,Submodule.range_subtype] at h
  exact h

theorem rank_formula :
    finrank k (range (T + U.comp p)) =
      finrank k (range (induced p T U)) + finrank k (forced p T) := by
  have he := (kernelSplit p T U).finrank_eq
  rw [Module.finrank_prod] at he
  have h := forced_dim p T
  have ht := (T + U.comp p).finrank_range_add_finrank_ker
  have hi := (induced p T U).finrank_range_add_finrank_ker
  have hp := (ker p).finrank_quotient_add_finrank
  omega

variable [FiniteDimensional k W]

def capacity := min (finrank k V - finrank k (common p T)) (finrank k W)

theorem capacity_eq : capacity p T =
    min (finrank k (V ⧸ ker p)) (finrank k (W ⧸ forced p T)) + finrank k (forced p T) := by
  have h := forced_dim p T
  have hp := (ker p).finrank_quotient_add_finrank
  have hw := (forced p T).finrank_quotient_add_finrank
  unfold capacity
  omega

theorem gap_eq : Nat.dist (finrank k V - finrank k (common p T)) (finrank k W) =
    Nat.dist (finrank k (V ⧸ ker p)) (finrank k (W ⧸ forced p T)) := by
  have h := forced_dim p T
  have hp := (ker p).finrank_quotient_add_finrank
  have hw := (forced p T).finrank_quotient_add_finrank
  unfold Nat.dist
  omega

theorem rank_le : finrank k (range (T + U.comp p)) ≤ capacity p T := by
  rw [capacity_eq,rank_formula]
  exact Nat.add_le_add_right
    (le_min (induced p T U).finrank_range_le (range (induced p T U)).finrank_le) _

omit [FiniteDimensional k W] in
theorem full_iff : capacity p T = min (finrank k V) (finrank k W) ↔
    finrank k (common p T) ≤ finrank k V - finrank k W := by
  have he := (common p T).finrank_le
  unfold capacity
  omega

end Rank
end Nilsson.Defect
