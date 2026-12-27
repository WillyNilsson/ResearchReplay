import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Sampling a standard Borel probability space on the unit interval
We supply the inverse distribution construction to avoid an
extra measure-isomorphism assumption in the statement about Lp.
-/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped unitInterval
namespace LpO

def quant (μ : Measure ℝ) (t : I) := sInf {x | (t:ℝ) ≤ cdf μ x}

theorem quant_le (μ : Measure ℝ) (x : ℝ) {t : I} (ht : 0 < t) (ht' : t < 1) :
    quant μ t ≤ x ↔ (t:ℝ) ≤ cdf μ x := by
  let S := {y | (t:ℝ) ≤ cdf μ y}
  have hs : S.Nonempty :=
    ((tendsto_cdf_atTop μ).eventually_const_lt (unitInterval.coe_lt_one.mpr ht')).exists.imp
      (fun _ he ↦ he.le)
  have hb : BddBelow S := by
    obtain ⟨y,hy⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const
      (unitInterval.coe_pos.mpr ht)).exists
    exact ⟨y,fun z hz ↦ le_of_not_gt fun h ↦ hy.not_ge
      (le_trans hz (monotone_cdf μ h.le))⟩
  refine ⟨fun h ↦ ?_,fun h ↦ csInf_le hb h⟩
  have hc : Tendsto (cdf μ) (𝓝[>] x) (𝓝 (cdf μ x)) :=
    ((cdf μ).right_continuous x).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt hs (lt_of_le_of_lt h (show x < y from hy))
  exact le_trans hz (monotone_cdf μ hzy.le)

theorem quant_meas (μ : Measure ℝ) : Measurable (quant μ) := by
  apply measurable_of_Iic
  intro x
  let E : Set I := {0,1}
  have he : E.Finite := by simp [E]
  let a : I := ⟨cdf μ x,cdf_nonneg μ x,cdf_le_one μ x⟩
  let S := quant μ ⁻¹' Iic x
  have h : S = (Iic a \ E) ∪ (S ∩ E) := by
    ext t
    by_cases h : t ∈ E
    · simp [h]
    · have h₀ : t ≠ 0 := fun hh ↦ h (by simp [E,hh])
      have h₁ : t ≠ 1 := fun hh ↦ h (by simp [E,hh])
      have hu := quant_le μ x (lt_of_le_of_ne bot_le (Ne.symm h₀)) (lt_of_le_of_ne le_top h₁)
      change t ∈ S ↔ (t ∈ Iic a ∧ t ∉ E) ∨ (t ∈ S ∧ t ∈ E)
      simpa only [h,not_false_eq_true,and_true,and_false,or_false] using (show t ∈ S ↔ t ∈ Iic a from hu)
  exact ((measurableSet_Iic.diff he.measurableSet).union (he.inter_of_right S).measurableSet).congr
    h.symm

theorem quant_pres (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (quant μ) volume μ := by
  refine ⟨quant_meas μ,?_⟩
  apply Measure.ext_of_Iic
  intro x
  let a : I := ⟨cdf μ x,cdf_nonneg μ x,cdf_le_one μ x⟩
  have he (c : I) : ∀ᵐ t : I, t ≠ c := by simp [ae_iff]
  rw [Measure.map_apply (quant_meas μ) measurableSet_Iic, ← ofReal_cdf μ x,
    ← show volume (Iic a) = ENNReal.ofReal (cdf μ x) from unitInterval.volume_Iic a]
  apply measure_congr
  filter_upwards [he 0,he 1] with t h₀ h₁
  exact propext (quant_le μ x (lt_of_le_of_ne bot_le (Ne.symm h₀)) (lt_of_le_of_ne le_top h₁))

theorem sample_interval {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ g : I → Ω, MeasurePreserving g volume μ := by
  let e := measurableEmbedding_embeddingReal Ω
  haveI : IsProbabilityMeasure (μ.map (embeddingReal Ω)) := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  have he : MeasurePreserving e.invFun (μ.map (embeddingReal Ω)) μ := by
    refine ⟨e.measurable_invFun,?_⟩
    rw [Measure.map_map e.measurable_invFun e.measurable,e.leftInverse_invFun.id,Measure.map_id]
  exact ⟨_,he.comp (quant_pres _)⟩

end LpO
