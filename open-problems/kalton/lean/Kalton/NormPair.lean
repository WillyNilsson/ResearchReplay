import Kalton.Bands

/-!
# Norming pairs and compatible projections

A pair of subspaces that norm one another produces a contraction onto
the first one. We use Hahn–Banach in the dual of the first subspace
and then reflexivity to realize the extension.
-/
noncomputable section
open Set NormedSpace

namespace Kalton
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to a subspace, as a bounded operator on the dual. -/
def restrictTo (U : Submodule ℝ E) : StrongDual ℝ E →L[ℝ] StrongDual ℝ U :=
  (ContinuousLinearMap.compL ℝ (↥U) E ℝ).flip U.subtypeL

theorem restrict_eval (U : Submodule ℝ E) (g : StrongDual ℝ E) (x : U) :
    restrictTo U g x = g x.val := rfl

theorem restrict_le (U : Submodule ℝ E) (g : StrongDual ℝ E) : ‖restrictTo U g‖ ≤ ‖g‖ :=
  (g.opNorm_comp_le U.subtypeL).trans (mul_le_of_le_one_right (norm_nonneg _) U.norm_subtypeL_le)

structure NormPair (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Submodule ℝ E
  V : Submodule ℝ (StrongDual ℝ E)
  closed : IsClosed (U : Set E)
  first : ∀ x ∈ U, ∀ b : ℝ, 0 ≤ b → (∀ g ∈ V, ‖g x‖ ≤ ‖g‖ * b) → ‖x‖ ≤ b
  second : ∀ g ∈ V, ‖restrictTo U g‖ = ‖g‖

namespace NormPair
variable (A : NormPair E)

private theorem lift_value {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (i : F →ₗᵢ[ℝ] G) (f : StrongDual ℝ F) :
    ∃ h : StrongDual ℝ G, ∀ a : F, h (i a) = f a := by
  let J := i.equivRange
  let t := f.comp J.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨h,hh,_⟩ := exists_extension_norm_eq i.range t
  refine ⟨h,fun a ↦ ?_⟩
  change h (J a).val = _
  rw [hh]
  change f (J.symm (J a)) = _
  rw [J.symm_apply_apply]

theorem realize (hr : ReflexiveSpace E) (x : E) :
    ∃ y ∈ A.U, ∀ g ∈ A.V, g y = g x := by
  let R : A.V →ₗᵢ[ℝ] StrongDual ℝ A.U :=
    ⟨((restrictTo A.U).comp A.V.subtypeL).toLinearMap,fun g ↦ A.second g.val g.property⟩
  let t := (inclusionInDoubleDual ℝ E x).comp A.V.subtypeL
  obtain ⟨w, hw⟩ := lift_value (F := ↥A.V) (G := StrongDual ℝ A.U) R t
  obtain ⟨y, hy⟩ := closed_subspace hr A.U A.closed w
  refine ⟨y.val,y.property,fun g hg ↦ ?_⟩
  let a : A.V := ⟨g,hg⟩
  have he : w (R a) = a.val x := hw a
  rw [← hy,dual_def] at he
  exact he

theorem unique {y z : E} (hy : y ∈ A.U) (hz : z ∈ A.U) (h : ∀ g ∈ A.V, g y = g z) :
    y = z := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply A.first _ (A.U.sub_mem hy hz) 0 le_rfl
  intro g hg
  rw [map_sub,h g hg,sub_self,norm_zero,mul_zero]

structure Cut (A : NormPair E) where
  P : E →L[ℝ] E
  mem : ∀ x, P x ∈ A.U
  eval : ∀ x, ∀ g ∈ A.V, g (P x) = g x
  short : ∀ x, ‖P x‖ ≤ ‖x‖

theorem cut_exists (hr : ReflexiveSpace E) : Nonempty A.Cut := by
  choose p hp h using A.realize hr
  have hb (x : E) : ‖p x‖ ≤ ‖x‖ := by
    apply A.first _ (hp x) ‖x‖ (norm_nonneg _)
    intro g hg
    rw [h x g hg]
    exact g.le_opNorm x
  let f : E →ₗ[ℝ] E :=
    { toFun := p
      map_add' := fun x y ↦ by
        apply A.unique (hp _) (A.U.add_mem (hp x) (hp y))
        intro g hg
        rw [h _ _ hg,map_add,map_add,h _ _ hg,h _ _ hg]
      map_smul' := fun c x ↦ by
        apply A.unique (hp _) (A.U.smul_mem c (hp x))
        intro g hg
        rw [h _ _ hg,map_smul,map_smul,h _ _ hg] }
  exact ⟨⟨f.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact hb x),hp,h,hb⟩⟩

variable {A}
theorem Cut.fix (P : A.Cut) {x : E} (hx : x ∈ A.U) : P.P x = x :=
  A.unique (P.mem x) hx (P.eval x)

theorem Cut.nested {B : NormPair E} (P : A.Cut) (Q : B.Cut)
    (hu : A.U ≤ B.U) (hv : A.V ≤ B.V) :
    (∀ x, P.P (Q.P x) = P.P x) ∧ (∀ x, Q.P (P.P x) = P.P x) := by
  refine ⟨fun x ↦ A.unique (P.mem _) (P.mem _) ?_, fun x ↦ Q.fix (hu (P.mem x))⟩
  intro g hg
  rw [P.eval _ g hg, P.eval _ g hg, Q.eval _ g (hv hg)]

end NormPair
end Kalton
