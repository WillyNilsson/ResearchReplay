module

public import Nilsson.AffineIntegralPathLift

/-!
Rational signed curves are the rational span of integral closed
straight paths. Every class in the exterior image is already a single
rational multiple of a closed integral short chain.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

variable (A : L → AffineMap I s) (τ : Fin s → ℝ)

def rationalCurves : Submodule ℚ (RationalPaths A τ) :=
  Submodule.span ℚ {y | ∃ p : Paths I, p ∈ straight I ∧ DownCycle A τ p ∧
    y = rationalClass A τ p}

theorem image_add {y z : RationalPaths A τ} (hy : ExteriorImage A τ y)
    (hz : ExteriorImage A τ z) : ExteriorImage A τ (y+z) := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨w,hw,rfl⟩ := hz
  have he : liftedBoundary A (x+w) = liftedBoundary A x + liftedBoundary A w := by
    simp only [liftedBoundary,Pi.add_apply,map_add,add_sub_add_comm,Finset.sum_add_distrib]
  have hr : readAll (x+w) = readAll x + readAll w := by
    funext l
    simp [readAll]
  exact ⟨x+w,by rw [he,hx,hw,add_zero],by rw [hr,map_add]⟩

theorem rational_curve_image (hτ : LinearIndependent ℚ τ) {y : RationalPaths A τ}
    (hy : y ∈ rationalCurves A τ) : ExteriorImage A τ y := by
  unfold rationalCurves at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p,hp,hc,rfl⟩ := hy
    exact curve_image A τ hτ hc ⟨p,hp,hc,by rw [sub_self]; exact Submodule.zero_mem _⟩
  | zero =>
    have he : readAll (0 : L → Exterior I s) = 0 := by funext l; simp [readAll]
    exact ⟨0,by simp [liftedBoundary],by rw [he,map_zero]⟩
  | add y z _ _ hy hz => exact image_add A τ hy hz
  | smul q y _ hy => exact image_smul A τ hy q

theorem image_short_multiple (hτ : LinearIndependent ℚ τ) {y : RationalPaths A τ}
    (hy : ExteriorImage A τ y) :
    ∃ (q : ℚ) (p : Paths I), ShortChain τ p ∧ DownCycle A τ p ∧
      y = q • rationalClass A τ p := by
  obtain ⟨z,d,hz,hd,he⟩ := image_multiple A τ hy
  obtain ⟨p,hp,hr⟩ := short_of_lift A τ hτ hd
  refine ⟨(z : ℚ)⁻¹,p,hp,represents_closed A τ hr,?_⟩
  have hc : rationalClass A τ p = rationalClass A τ (based A τ d) := by
    rw [rationalClass_eq]
    exact ⟨1,one_ne_zero,by rw [one_smul]; exact
      (represents_iff A τ (represents_cycle A τ hr) p).mp hr⟩
  rw [hc,he,← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀]
  exact_mod_cast hz

theorem rational_curve_lift (hτ : LinearIndependent ℚ τ) (y : RationalPaths A τ) :
    y ∈ rationalCurves A τ ↔ ExteriorImage A τ y := by
  refine ⟨rational_curve_image A τ hτ,?_⟩
  intro hy
  obtain ⟨q,p,hp,hc,rfl⟩ := image_short_multiple A τ hτ hy
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,short_straight τ hp,hc,rfl⟩)

end Nilsson.Affine.Edge
