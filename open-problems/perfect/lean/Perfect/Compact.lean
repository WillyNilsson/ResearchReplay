import Perfect.Descend

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

/-- A compact null set can simultaneously hit every member of a compact
family of nonconstant affine images in a nonempty perfect set. -/
theorem compact_hits {P : Set ℝ} (hP : Perfect P) (hp : P.Nonempty) (hc : IsCompact P)
    {Q : Set Params} (hQ : IsCompact Q) (hq : ∀ θ ∈ Q, θ.2 ≠ 0)
    (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    ∃ K : Set ℝ, IsCompact K ∧ μ K = 0 ∧
      ∀ θ ∈ Q, ∃ A : Set ℝ, Perfect A ∧ A.Nonempty ∧ A ⊆ (aff θ '' P) ∩ K := by
  let C : Patch := ⟨Q,hQ,hq,P,hc,hP.acc,hp⟩
  let S := picture {C}
  let ν := μ.restrict S
  haveI : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (picture_compact {C}).measure_lt_top.ne
  obtain ⟨F,hF,h⟩ := tower C ν
  let K := ⋂ n, picture (F n)
  have hs : K ⊆ S := by
    unfold K S
    rw [← hF]
    exact iInter_subset _ 0
  have hk : IsCompact K :=
    (picture_compact {C}).of_isClosed_subset
      (isClosed_iInter fun n ↦ (picture_compact (F n)).isClosed) hs
  have hz : ν K = 0 := by
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    by_contra! h'
    obtain ⟨n,hn⟩ := small_one h'
    have hne := measureReal_mono (μ := ν) (show K ⊆ picture (F (n+1)) from iInter_subset _ _)
    exact (not_lt_of_ge hne) ((h n).2.trans hn)
  have hm : μ K = 0 := by
    rwa [show ν = μ.restrict S from rfl, Measure.restrict_apply hk.measurableSet,
        inter_eq_self_of_subset_left hs] at hz
  refine ⟨K,hk,hm,?_⟩
  intro θ hθ
  exact ⟨_,kernel_image (F := F) (C := C) (θ := θ) (fun n ↦ (h n).1) hF hθ⟩

theorem perfect_piece {P : Set ℝ} (hP : Perfect P) (hp : P.Nonempty) :
    ∃ V : Set ℝ, Perfect V ∧ V.Nonempty ∧ IsCompact V ∧ V ⊆ P := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨h,n⟩ := hP.closure_nhds_inter a ha (Metric.mem_ball_self zero_lt_one) Metric.isOpen_ball
  refine ⟨_,h,n,?_,closure_minimal inter_subset_right hP.closed⟩
  exact (isCompact_closedBall a 1).of_isClosed_subset isClosed_closure
    (closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall)

def box (n : ℕ) : Set Params :=
  (Icc (-(n:ℝ)) n ×ˢ Icc (-(n:ℝ)) n) ∩ {θ | 1 ≤ n * |θ.2|}

theorem box_compact (n : ℕ) : IsCompact (box n) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_snd.abs))

theorem box_nonzero (n : ℕ) : ∀ θ ∈ box n, θ.2 ≠ 0 := by
  intro θ hθ h
  have hh : 1 ≤ n * |θ.2| := hθ.2
  norm_num [h] at hh

theorem box_exists (θ : Params) (hθ : θ.2 ≠ 0) : ∃ n, θ ∈ box n := by
  have ht := abs_pos.mpr hθ
  have hx := abs_nonneg θ.1
  have ht' : 0 < 1 / |θ.2| := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (|θ.1|+|θ.2|+1/|θ.2|)
  exact ⟨n,⟨abs_le.mp (by linarith), abs_le.mp (by linarith)⟩,
    (div_le_iff₀ ht).mp (by linarith)⟩

/-- Countable exhaustion gives one σ-compact null set for all translations
and all nonzero real dilations. -/
theorem all_hits {P : Set ℝ} (hP : Perfect P) (hp : P.Nonempty)
    (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    ∃ M : Set ℝ, IsSigmaCompact M ∧ μ M = 0 ∧
      ∀ θ : Params, θ.2 ≠ 0 → ∃ A : Set ℝ, Perfect A ∧ A.Nonempty ∧ A ⊆ (aff θ '' P) ∩ M := by
  obtain ⟨V,hV,hv,hc,hs⟩ := perfect_piece hP hp
  choose K hk hm ha using fun n ↦ compact_hits hV hv hc (box_compact n) (box_nonzero n) μ
  refine ⟨⋃ n, K n,⟨K,hk,rfl⟩,measure_iUnion_null hm,?_⟩
  intro θ hθ
  obtain ⟨n,hn⟩ := box_exists θ hθ
  obtain ⟨A,hA,hp',hA'⟩ := ha n θ hn
  exact ⟨A,hA,hp',hA'.trans (inter_subset_inter (image_mono hs) (subset_iUnion K n))⟩

end PerfectCopies
