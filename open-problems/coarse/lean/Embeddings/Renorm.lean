import Embeddings.Correction

/-!
# A graph norm that preserves all sufficiently large distances exactly

The graph of 256 times a contraction T carries the maximum norm. Its first
projection is bi-Lipschitz. An exact continuous coarse section of T now
becomes expansive and distance preserving beyond one.
-/
noncomputable section
open Set TopologicalSpace
namespace Coarse

variable {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def graph256 (T : Z →L[ℝ] A) : Submodule ℝ (Z × A) :=
  ((256 : ℝ) • T).toLinearMap.graph

abbrev Scaled (T : Z →L[ℝ] A) := ↥(graph256 T)

variable (T : Z →L[ℝ] A)

instance scaled_complete [CompleteSpace A] [CompleteSpace Z] : CompleteSpace (Scaled T) := by
  have hc : IsClosed (graph256 T : Set (Z × A)) :=
    isClosed_eq continuous_snd (((256 : ℝ) • T).continuous.comp continuous_fst)
  exact hc.completeSpace_coe

instance scaled_sep [SeparableSpace A] [SeparableSpace Z] : SeparableSpace (Scaled T) :=
  (IsSeparable.of_separableSpace (graph256 T : Set (Z × A))).separableSpace

def proj (x : Scaled T) : Z := x.val.1

lemma proj_uc : UniformContinuous (proj T) :=
  uniformContinuous_fst.comp uniformContinuous_subtype_val

lemma proj_lower (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (x y : Scaled T) :
    dist x y ≤ 256 * dist (proj T x) (proj T y) := by
  rw [dist_eq_norm, dist_eq_norm]
  let z := x - y
  have hz : z.val.2 = (256 : ℝ) • T z.val.1 := z.property
  change ‖z.val‖ ≤ (256 : ℝ) * ‖z.val.1‖
  rw [Prod.norm_def, hz, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact max_le (by linarith [norm_nonneg z.val.1]) (by linarith [hT z.val.1])

/-- Exact preservation outside the unit interval, and a uniform bound of
one on the additive error. For inputs strictly less than one apart the
output distance is again strictly below one. -/
def ExactAtOne {P Q : Type*} [MetricSpace P] [MetricSpace Q] (f : P → Q) : Prop :=
  Continuous f ∧ ∀ x y, dist x y ≤ dist (f x) (f y) ∧
    (1 ≤ dist x y → dist (f x) (f y) = dist x y) ∧
    (dist x y < 1 → dist (f x) (f y) < 1)

lemma exact_section [CompleteSpace Z] (f : A → Z)
    (hf : ∀ x, dist (T (f x)) x < 1)
    (hb : ∀ x y, dist (f x) (f y) ≤ 5 * dist x y + 16) :
    ∃ j : A → Scaled T, ExactAtOne j := by
  obtain ⟨r, hr, h, h'⟩ := continuous_section T f hf hb
  let c : ℝ := (256 : ℝ)⁻¹
  let j : A → Scaled T := fun x => ⟨(c • r x, x), by
    change x = (256 : ℝ) • T (c • r x)
    rw [map_smul, h, smul_smul]
    norm_num [c]⟩
  refine ⟨j, ?_, fun x y => ?_⟩
  · exact ((continuous_const.smul hr).prodMk continuous_id).subtype_mk _
  · have hd : dist (j x) (j y) = max (c * dist (r x) (r y)) (dist x y) := by
      change dist (c • r x, x) (c • r y, y) = _
      rw [Prod.dist_eq, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by unfold c; positivity), dist_eq_norm (r x)]
    rw [hd]
    unfold c
    refine ⟨le_max_right _ _, fun hh => max_eq_right ?_, fun hh => max_lt ?_ hh⟩
    · linarith [h' x y]
    · linarith [h' x y]

end Coarse
