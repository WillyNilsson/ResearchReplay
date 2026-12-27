import Kalton.Main

/-!
# Countable subsets of reflexive spaces of arbitrary density

Taking the closed linear span is harmless. Here we include the usual
argument by separation and extension of functionals.
-/
noncomputable section
open Set Filter NormedSpace TopologicalSpace
namespace Kalton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closed_subspace (hr : ReflexiveSpace E) (P : Submodule ℝ E)
    (hc : IsClosed (P : Set E)) : ReflexiveSpace P := by
  let R : StrongDual ℝ E →L[ℝ] StrongDual ℝ P :=
    (ContinuousLinearMap.compL ℝ (↥P) E ℝ).flip P.subtypeL
  have he (f : StrongDual ℝ E) (x : P) : R f x = f x.val := rfl
  intro w
  obtain ⟨x, hx⟩ := hr (w.comp R)
  have heq (f : StrongDual ℝ E) : f x = w (R f) := by
    rw [← ContinuousLinearMap.comp_apply, ← hx, dual_def]
  have hm : x ∈ P := by
    by_contra hn
    obtain ⟨f,t,ht,hf⟩ := geometric_hahn_banach_closed_point P.convex hc hn
    have ht0 : 0 < t := by simpa using ht _ P.zero_mem
    have hzero : R f = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      rw [he, ContinuousLinearMap.zero_apply]
      by_contra hne
      have hh := ht _ (P.smul_mem (t / f y.val) y.property)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hh
      exact lt_irrefl _ hh
    rw [heq, hzero, map_zero] at hf
    exact ht0.not_ge hf.le
  let z : P := ⟨x,hm⟩
  refine ⟨z, ContinuousLinearMap.ext fun g ↦ ?_⟩
  obtain ⟨f, hf, _⟩ := exists_extension_norm_eq P g
  have hg : R f = g := ContinuousLinearMap.ext (fun y ↦ (he f y).trans (hf y))
  rw [dual_def, ← hf z, ← hg, ← heq]

/-- Pull the stable metric back along any countably indexed family.
An injective family is unnecessary here. -/
theorem countable_restriction (hr : ReflexiveSpace E) {I : Type*} [Countable I]
    (f : I → E) : ∃ D : I → I → ℝ, StableU D ∧ (∀ i j, D i j = D j i) ∧
      ∀ i j, ‖f i - f j‖ / 3 ≤ D i j ∧ D i j ≤ ‖f i - f j‖ := by
  let P := Submodule.span ℝ (Set.range f)
  let Q := P.topologicalClosure
  have hs : IsSeparable (P : Set E) := (Set.countable_range f).isSeparable.span
  have hQ : IsSeparable (Q : Set E) := hs.closure
  letI : SeparableSpace (↥Q) := hQ.separableSpace
  let g : I → Q := fun i ↦ ⟨f i, P.le_topologicalClosure (Submodule.subset_span
    (show f i ∈ Set.range f from ⟨i,rfl⟩))⟩
  have ht := closed_subspace hr Q P.isClosed_topologicalClosure
  obtain ⟨S⟩ := exists_system ht
  refine ⟨fun i j ↦ S.rho (g i) (g j), ?_, fun _ _ ↦ S.comm _ _,
    fun i j ↦ ⟨S.lower (g i) (g j),S.upper (g i) (g j)⟩⟩
  intro X Y hb U V u v a b h
  exact S.stableU ht (g ∘ X) (g ∘ Y) hb U V u v a b h

end Kalton
