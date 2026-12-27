import Perfect.Open

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

abbrev Params := ℝ × ℝ

def aff (θ : Params) (a : ℝ) : ℝ := θ.1 + θ.2*a

theorem aff_continuous : Continuous (fun z : Params × ℝ ↦ aff z.1 z.2) :=
  continuous_fst.fst.add (continuous_fst.snd.mul continuous_snd)

theorem aff_at (θ : Params) : Continuous (aff θ) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem keep_preperfect {P : Set ℝ} (hP : Preperfect P)
    {f : ℝ → ℝ} (hf : Continuous f) (hi : Function.Injective f) :
    Preperfect (f '' P) := by
  rw [preperfect_iff_nhds]
  rintro _ ⟨x,hx,rfl⟩ U hU
  obtain ⟨y,⟨hy,hy'⟩,hne⟩ :=
    preperfect_iff_nhds.mp hP x hx _ (hf.continuousAt.preimage_mem_nhds hU)
  exact ⟨f y,⟨hy,mem_image_of_mem f hy'⟩,hi.ne hne⟩

private def Light (P : Set ℝ) (μ : Measure ℝ) (Q : Set Params) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H, IsOpen H ∧ μ.real H < ε ∧
    ∀ θ ∈ Q, ∃ a ∈ P, aff θ a ∈ H

theorem open_family {P : Set ℝ} (hP : Preperfect P) (hp : P.Nonempty)
    {Q : Set Params} (hQ : IsCompact Q) (hq : ∀ θ ∈ Q, θ.2 ≠ 0)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ H, IsOpen H ∧ μ.real H < ε ∧ ∀ θ ∈ Q, ∃ a ∈ P, aff θ a ∈ H := by
  suffices hh : Light P μ Q from hh ε hε
  refine hQ.induction_on (p := Light P μ) ?_ ?_ ?_ ?_
  · exact fun δ hd ↦ ⟨∅,isOpen_empty,by simpa using hd,by simp⟩
  · intro S T h hT δ hd
    obtain ⟨H,ho,hq',hc⟩ := hT δ hd
    exact ⟨H,ho,hq',fun θ hθ ↦ hc θ (h hθ)⟩
  · intro S T hS hT δ hd
    obtain ⟨H,ho,hq',hc⟩ := hS (δ/2) (by positivity)
    obtain ⟨G,go,gq,gc⟩ := hT (δ/2) (by positivity)
    refine ⟨H ∪ G,ho.union go, lt_of_le_of_lt (measureReal_union_le H G) (by linarith),?_⟩
    rintro θ (hθ|hθ)
    · obtain ⟨a,ha,hy⟩ := hc θ hθ
      exact ⟨a,ha,.inl hy⟩
    · obtain ⟨a,ha,hy⟩ := gc θ hθ
      exact ⟨a,ha,.inr hy⟩
  · intro θ hθ
    let r := θ.2 / (3/2)
    have hr : r ≠ 0 := div_ne_zero (hq θ hθ) (by norm_num)
    let T := {φ : Params | φ.2 / r ∈ Ioo (1:ℝ) 2}
    have ht : θ ∈ T := by
      have hh : θ.2 / r = 3/2 := by
        unfold r
        field_simp [hq θ hθ]
      change θ.2/r ∈ Ioo (1:ℝ) 2
      rw [hh]
      norm_num
    have ho : IsOpen T := isOpen_Ioo.preimage (continuous_snd.div_const r)
    refine ⟨T,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ht),?_⟩
    intro δ hd
    let f (z : ℝ) := r*z
    have hf : Continuous f := continuous_const.mul continuous_id
    have hi : Function.Injective f := fun _ _ he ↦ mul_left_cancel₀ hr he
    obtain ⟨H,hH,hH',hc⟩ :=
      open_range (keep_preperfect hP hf hi) (hp.image f) μ hd
    refine ⟨H,hH,hH',?_⟩
    intro φ hφ
    obtain ⟨_,⟨a,ha,rfl⟩,hy⟩ := hc (φ.2/r) (Ioo_subset_Icc_self hφ) φ.1
    have he : φ.1 + φ.2/r * f a = aff φ a := by
      unfold f aff
      field_simp
    exact ⟨a,ha,he ▸ hy⟩

end PerfectCopies
