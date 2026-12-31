module

public import Nilsson.AffineRationalPaths

/-!
The image of rational closed exterior cycles, computed in the tensor
product rationalization of the integral path group. There is no input
about the degree-two part of a presentation.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

variable (A : L → AffineMap I s) (τ : Fin s → ℝ)

def ExteriorImage (y : RationalPaths A τ) : Prop :=
  ∃ x : L → Exterior I s, liftedBoundary A x = 0 ∧ rationalBased A τ (readAll x) = y

omit [Fintype L] [Fintype I] in
theorem read_smul (x : L → Exterior I s) (q : ℚ) :
    readAll (q • x) = q • readAll x := by
  funext l
  simp [readAll]

theorem image_smul {y : RationalPaths A τ} (h : ExteriorImage A τ y) (q : ℚ) :
    ExteriorImage A τ (q • y) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨q • x,by rw [lifted_smul,hx,smul_zero],by rw [read_smul,map_smul]⟩

theorem image_multiple {y : RationalPaths A τ} (h : ExteriorImage A τ y) :
    ∃ (z : ℤ) (d : L → I → ℤ), z ≠ 0 ∧ Liftable A d ∧
      rationalClass A τ (based A τ d) = z • y := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨z,d,hz,he⟩ := clear_denominators (readAll x)
  refine ⟨z,d,hz,⟨(z : ℚ) • x,by rw [lifted_smul,hx,smul_zero],?_⟩,?_⟩
  · have h' : readAll ((z : ℚ) • x) = rationalChain d := by
      rw [read_smul,Int.cast_smul_eq_zsmul,he]
    exact fun l i => congrFun (congrFun h' l) i
  rw [← rationalBased_chain,← he,map_zsmul]

theorem curve_image (hτ : LinearIndependent ℚ τ) {p : Paths I} (hp : DownCycle A τ p)
    (h : HasCurve A τ p) : ExteriorImage A τ (rationalClass A τ p) := by
  obtain ⟨d,hc,he⟩ := (based_reduction A τ p).mp hp
  obtain ⟨x,hx,hx'⟩ := curve_to_lift A τ hτ hc he h
  have he' : readAll x = rationalChain d := funext fun l => funext (hx' l)
  refine ⟨x,hx,?_⟩
  rw [he',rationalBased_chain,eq_comm,rationalClass_eq]
  exact ⟨1,one_ne_zero,by simpa only [one_smul] using he⟩

theorem short_of_image (hτ : LinearIndependent ℚ τ) {p : Paths I} (hp : DownCycle A τ p)
    (h : ExteriorImage A τ (rationalClass A τ p)) : HasShortCurve A τ p := by
  obtain ⟨z,d,hz,hd,he⟩ := image_multiple A τ h
  rw [← map_zsmul,eq_comm,rationalClass_eq] at he
  obtain ⟨w,hw,hwe⟩ := he
  rw [← short_reduction A τ hτ hp,← curve_saturated A τ hτ hp z hz,
    ← curve_saturated A τ hτ (downCycle_smul A τ hp z) w hw]
  apply short_to_curve A τ
  apply lift_to_short A τ hτ (d := w • d)
  · rw [based_smul,← smul_sub]
    exact hwe
  rw [← balance_iff,balance_saturated A d w hw,balance_iff]
  exact hd

theorem integral_path_lift (hτ : LinearIndependent ℚ τ) {p : Paths I} (hp : DownCycle A τ p) :
    HasCurve A τ p ↔ ExteriorImage A τ (rationalClass A τ p) :=
  ⟨curve_image A τ hτ hp,fun h => short_to_curve A τ (short_of_image A τ hτ hp h)⟩

theorem integral_short_lift (hτ : LinearIndependent ℚ τ) {p : Paths I} (hp : DownCycle A τ p) :
    HasShortCurve A τ p ↔ ExteriorImage A τ (rationalClass A τ p) :=
  (short_reduction A τ hτ hp).symm.trans (integral_path_lift A τ hτ hp)

end Nilsson.Affine.Edge
