import Kalton.Profiles

/-!
# Minimizing profiles on sets of blocks

For a fixed profile the minimum varies continuously when the coordinates
of the set converge one by one. The upper bound uses a finite support.
The lower bound uses a weak limit of minimizing points.
-/
noncomputable section
open Set Filter Topology
namespace Kalton.Bands
open Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} {U : Ultrafilter J} {X : J → E}
variable (B : Bands E)

def valAt (P : Profile E) (A : Set B.I) : ℝ := ⨅ z : B.space A, P.F z.val

theorem val_nonneg (P : Profile E) (A : Set B.I) : 0 ≤ B.valAt P A :=
  le_ciInf (fun _ ↦ P.nonneg _)

theorem val_le (P : Profile E) {A : Set B.I} {z : E} (hz : z ∈ B.space A) :
    B.valAt P A ≤ P.F z := by
  apply ciInf_le (f := fun z : B.space A ↦ P.F z.val) _ (⟨z,hz⟩ : B.space A)
  exact ⟨0,forall_mem_range.mpr (fun z ↦ P.nonneg _)⟩

theorem val_zero (P : Profile E) (A : Set B.I) : B.valAt P A ≤ P.F 0 :=
  B.val_le P (B.space A).zero_mem

theorem val_empty (P : Profile E) : B.valAt P ∅ = P.F 0 := by
  refine le_antisymm (B.val_zero _ _) (le_ciInf ?_)
  intro z
  rw [B.space_empty _ z.property]

theorem val_mono (P : Profile E) {A D : Set B.I} (h : A ⊆ D) :
    B.valAt P D ≤ B.valAt P A :=
  le_ciInf (fun x ↦ B.val_le P (B.space_mono h x.property))

theorem val_near (P : Profile E) (A : Set B.I) {ε : ℝ} (he : 0 < ε) :
    ∃ z ∈ B.space A, P.F z < B.valAt P A + ε := by
  obtain ⟨z,hz⟩ := exists_lt_of_ciInf_lt (f := fun z : B.space A ↦ P.F z.val)
    (show B.valAt P A < B.valAt P A + ε from lt_add_of_pos_right _ he)
  exact ⟨z.val,z.property,hz⟩

theorem minimizer (hr : ReflexiveSpace E) (P : Profile E) (A : Set B.I) :
    ∃ z ∈ B.space A, P.F z = B.valAt P A ∧ ‖z‖ ≤ 2 * P.F 0 := by
  let e := fun i : ℕ ↦ (1:ℝ)/(i+1)
  choose Y hY ht using fun i : ℕ ↦ B.val_near P A (show 0 < e i by unfold e; positivity)
  have he : NormBounded Y := by
    refine ⟨2 * P.F 0 + 1,by linarith [P.nonneg 0],fun i ↦ ?_⟩
    have hu : e i ≤ 1 := by
      unfold e
      exact one_div_le_one_div_of_le (by norm_num) (by simp : (1:ℝ) ≤ i+1) |>.trans (by norm_num)
    linarith [ht i,P.proper (Y i),B.val_zero P A]
  let V := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨z,hz⟩ := weakly_exists hr he V
  have hm := B.weak_space (Settles.const V A) hz (Eventually.of_forall hY)
  have hub : P.F z ≤ B.valAt P A := by
    apply le_of_forall_pos_le_add
    intro ε hε
    apply P.lsc hz
    have ht0 : Tendsto e V (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
    filter_upwards [ht0.eventually_lt_const hε] with i hi
    linarith [ht i]
  exact ⟨z,hm,le_antisymm hub (B.val_le P hm),by linarith [P.proper z,B.val_zero P A]⟩

theorem moving_val (hr : ReflexiveSpace E) (P : Profile E) {a : J → Set B.I} {A : Set B.I}
    (ha : Settles U a A) : Tendsto (fun i ↦ B.valAt P (a i)) U (𝓝 (B.valAt P A)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr'
    by_contra hn
    have hh := Ultrafilter.eventually_not.mpr hn
    choose z hz hv hm using fun i ↦ B.minimizer hr P (a i)
    obtain ⟨u,hu⟩ := weakly_exists hr
      (show NormBounded z from
        ⟨2 * P.F 0+1,by linarith [P.nonneg 0],fun i ↦ (hm i).trans (by linarith)⟩) U
    have hl := B.val_le P (B.weak_space ha hu (Eventually.of_forall hz))
    refine hr'.not_ge (hl.trans (P.lsc hu ?_))
    filter_upwards [hh] with i hi
    exact (hv i).trans_le (le_of_not_gt hi)
  · intro r hr'
    obtain ⟨u,hu,he,_⟩ := B.minimizer hr P A
    obtain ⟨D,w,hd,hs,hw,hc⟩ := B.approx hu (sub_pos.mpr hr')
    have h' := P.short w u
    rw [norm_sub_rev] at h'
    filter_upwards [ha.below hd hs] with i hi
    exact (B.val_le P (B.space_mono hi hw)).trans_lt (by linarith)

theorem val_pt_lip (x y : E) (A : Set B.I) :
    B.valAt (pt x) A ≤ B.valAt (pt y) A + ‖x-y‖ := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro z
  change _ ≤ ‖y - z.val‖
  have h : B.valAt (pt x) A ≤ ‖x - z.val‖ := B.val_le _ z.property
  linarith [norm_sub_le_norm_sub_add_norm_sub x y z.val]

theorem val_const_coset (x y : E) {A : Set B.I} (h : x-y ∈ B.space A) :
    B.valAt (pt x) A ≤ B.valAt (pt y) A := by
  apply le_ciInf
  intro z
  have h' : B.valAt (pt x) A ≤ ‖x - ((x-y) + z.val)‖ :=
    B.val_le _ ((B.space A).add_mem h z.property)
  rw [← sub_sub,sub_sub_cancel] at h'
  exact h'

end Kalton.Bands
