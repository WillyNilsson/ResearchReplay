import Bidual.Separable
import Bidual.Separation

/-!
# An equivalent graph norm with separable bidual
-/
noncomputable section
open TopologicalSpace
namespace Bidual.Exact

section Transfer
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

def transpose (L : A →L[ℝ] B) : StrongDual ℝ B →L[ℝ] StrongDual ℝ A :=
  (ContinuousLinearMap.compL ℝ A B ℝ).flip L

lemma transfer (L : A →L[ℝ] B) (R : B →L[ℝ] A) (h : ∀ b, L (R b) = b)
    (hs : SeparableSpace (StrongDual ℝ (StrongDual ℝ A))) :
    SeparableSpace (StrongDual ℝ (StrongDual ℝ B)) := by
  letI := hs
  have he : Function.Surjective (transpose (transpose L)) := by
    intro w
    refine ⟨transpose (transpose R) w,?_⟩
    ext f
    change w (transpose R (transpose L f)) = w f
    apply congrArg w
    ext b
    change f (L (R b)) = f b
    rw [h]
  exact he.denseRange.separableSpace (transpose (transpose L)).continuous

def graph (T : A →L[ℝ] B) : Submodule ℝ (A × B) := ((256:ℝ) • T).toLinearMap.graph
abbrev Tagged (T : A →L[ℝ] B) := ↥(graph T)

variable (T : A →L[ℝ] B)

instance tagComplete [CompleteSpace A] [CompleteSpace B] : CompleteSpace (Tagged T) := by
  have hc : IsClosed (graph T : Set (A × B)) :=
    isClosed_eq continuous_snd (((256:ℝ) • T).continuous.comp continuous_fst)
  exact hc.completeSpace_coe

def includeTag : A →L[ℝ] Tagged T :=
  (((256:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ A)).prod T).codRestrict (graph T) (by
    intro x
    change T x = (256:ℝ) • T ((256:ℝ)⁻¹ • x)
    rw [map_smul,smul_smul,mul_inv_cancel₀ (by norm_num : (256:ℝ) ≠ 0),one_smul])

def forgetTag : Tagged T →L[ℝ] A :=
  (256:ℝ) • (ContinuousLinearMap.fst ℝ A B).comp (graph T).subtypeL

lemma tag_surj (z : Tagged T) : includeTag T (forgetTag T z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · change (256:ℝ)⁻¹ • (256:ℝ) • z.val.1 = z.val.1
    rw [inv_smul_smul₀ (by norm_num : (256:ℝ) ≠ 0)]
  · change T ((256:ℝ) • z.val.1) = z.val.2
    rw [map_smul]
    exact (show z.val.2 = (256:ℝ) • T z.val.1 from z.property).symm

lemma tag_norm (z : A) : ‖includeTag T z‖ = max (‖z‖/256) ‖T z‖ := by
  change ‖((256:ℝ)⁻¹ • z,T z)‖ = _
  rw [Prod.norm_def]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (256:ℝ)⁻¹),inv_mul_eq_div]

end Transfer

abbrev Y := Tagged measurements

instance (priority := high) yGroup : NormedAddCommGroup Y :=
  Submodule.normedAddCommGroup _
instance (priority := high) ySpace : NormedSpace ℝ Y :=
  Submodule.normedSpace _
instance completeY : CompleteSpace Y := tagComplete _

set_option maxHeartbeats 850000

theorem sep : SeparableSpace (StrongDual ℝ (StrongDual ℝ Y)) :=
  transfer (includeTag measurements) (forgetTag measurements) (tag_surj _) bidual_separable

def image (x : X) : Y := includeTag measurements (series x)

lemma bounds (x y : X) :
    dist x y ≤ 3 * dist (image x) (image y) ∧ dist (image x) (image y) ≤ rate (dist x y) := by
  rw [dist_eq_norm (image x) (image y)]
  unfold image
  rw [← ContinuousLinearMap.map_sub (includeTag measurements) (series x) (series y),tag_norm]
  constructor
  · exact (measure_lower _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  · exact max_le (by linarith [series_bound x y]) ((measure_upper _ _).trans (le_rate _))

end Bidual.Exact

