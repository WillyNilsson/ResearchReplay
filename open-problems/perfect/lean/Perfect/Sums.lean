import Perfect.Compact

open Set MeasureTheory Filter Topology
open scoped Pointwise
noncomputable section

namespace PerfectCopies

def parameters (z : ℝ × ℝ) : Params := (z.1/z.2,-1/z.2)

private theorem from_hit {b r : ℝ} (hr : r ≠ 0) {P M : Set ℝ}
    (h : ((aff (parameters (b,r)) '' P) ∩ M).Nonempty) : b ∈ P + r • M := by
  obtain ⟨_,⟨a,ha,rfl⟩,hm⟩ := h
  refine Set.mem_add.mpr ⟨a,ha,_,Set.mem_smul_set.mpr ⟨_,hm,rfl⟩,?_⟩
  change a + r * (b/r + -1/r * a) = b
  field_simp
  ring

/-- Jung--Lai Conjecture 4.8, also Jung--Lai--Mooroogen Conjecture 3.4.
The same proof works with any prescribed Borel measure finite on compact sets. -/
theorem sum_all {P : Set ℝ} (hP : Perfect P) (hp : P.Nonempty)
    (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    ∃ M : Set ℝ, IsSigmaCompact M ∧ μ M = 0 ∧ ∀ r : ℝ, r ≠ 0 → P + r • M = univ := by
  obtain ⟨M,hM,hn,hh⟩ := all_hits hP hp μ
  refine ⟨M,hM,hn,?_⟩
  intro r hr
  apply Set.eq_univ_of_forall
  intro b
  obtain ⟨_,_,ha,hs⟩ := hh (parameters (b,r)) (div_ne_zero (by norm_num) hr)
  exact from_hit hr (ha.mono hs)

/-- Uniform interval conclusion suggested by Jung--Lai Proposition 4.9.
The two compact sets of scales and translations need not be intervals. -/
theorem sum_compact {P : Set ℝ} (hP : Perfect P) (hp : P.Nonempty)
    {B L : Set ℝ} (hB : IsCompact B) (hL : IsCompact L) (hl : 0 ∉ L)
    (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    ∃ K : Set ℝ, IsCompact K ∧ μ K = 0 ∧ ∀ r ∈ L, B ⊆ P + r • K := by
  obtain ⟨V,hV,hv,hc,hs⟩ := perfect_piece hP hp
  have hne : ∀ z ∈ B ×ˢ L, (z : ℝ × ℝ).2 ≠ 0 :=
    fun z hz he ↦ hl (he ▸ hz.2)
  have ht : ContinuousOn parameters (B ×ˢ L) :=
    (continuous_fst.continuousOn.div continuous_snd.continuousOn hne).prodMk
      (continuous_const.continuousOn.div continuous_snd.continuousOn hne)
  have hQ := (hB.prod hL).image_of_continuousOn ht
  have hq : ∀ θ ∈ parameters '' (B ×ˢ L), θ.2 ≠ 0 := by
    rintro θ ⟨z,hz,rfl⟩
    exact div_ne_zero (by norm_num) (hne _ hz)
  obtain ⟨K,hK,hm,hh⟩ := compact_hits hV hv hc hQ hq μ
  refine ⟨K,hK,hm,?_⟩
  intro r hr b hb
  obtain ⟨_,_,ha,hh'⟩ := hh (parameters (b,r)) ⟨(b,r),⟨hb,hr⟩,rfl⟩
  exact from_hit (hne (b,r) ⟨hb,hr⟩)
    (ha.mono (hh'.trans (inter_subset_inter (image_mono hs) Subset.rfl)))

/-- The positive-measure version of Erdős's question for all sets with
uncountable closure, without any measurability assumption on the pattern. -/
theorem erdos_uncountable {A : Set ℝ} (hA : ¬ (closure A).Countable)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧ 1-ε < volume.real E ∧
      ∀ x t : ℝ, t ≠ 0 → ∃ a ∈ A, x+t*a ∉ E := by
  obtain ⟨P,hP,hp,hs⟩ :=
    exists_perfect_nonempty_of_isClosed_of_not_countable isClosed_closure hA
  obtain ⟨M,⟨K,hK,eK⟩,hm,hh⟩ := all_hits hP hp volume
  have hm' : MeasurableSet M := by
    rw [← eK]
    exact MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet
  have he : volume (Icc (0:ℝ) 1 \ M) = 1 := by
    rw [measure_diff_null hm, Real.volume_Icc]
    norm_num
  have he' : volume (Icc (0:ℝ) 1 \ M) ≠ ⊤ := by simp [he]
  have hr : ENNReal.ofReal (max (1-ε) 0) < volume (Icc (0:ℝ) 1 \ M) := by
    rw [he, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact max_lt (by linarith) zero_lt_one
  obtain ⟨E,hE,hc,hq⟩ :=
    (measurableSet_Icc.diff hm').exists_lt_isCompact_of_ne_top he' hr
  have hq' := (ENNReal.ofReal_lt_iff_lt_toReal (le_max_right _ _)
    (hc.measure_lt_top.ne)).mp hq
  refine ⟨E,hc,fun a ha ↦ (hE ha).1,lt_of_le_of_lt (le_max_left _ _) hq',?_⟩
  intro x t ht
  by_contra! h
  have hi : closure A ⊆ aff (x,t) ⁻¹' E :=
    closure_minimal (fun a ha ↦ h a ha) (hc.isClosed.preimage (aff_at _))
  obtain ⟨V,_,⟨y,hy⟩,hv⟩ := hh (x,t) ht
  obtain ⟨⟨a,ha,rfl⟩,hm''⟩ := hv hy
  exact (hE (hi (hs ha))).2 hm''

end PerfectCopies
