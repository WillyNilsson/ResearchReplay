import Kalton.Levels

/-!
# Recovering an arbitrary mask from finite masks

The directed inequalities are upper semicontinuous in the mask. For
anchor tests we use the order on sets and only approximate from below.
-/
noncomputable section
open Set Filter Topology
namespace Kalton.Bands
open Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} {U : Ultrafilter J} {X : J → E}
variable {B : Bands E} {a : J → Set B.I} {A : Set B.I}
variable {P Q : Profile E} {r s : ℝ}

theorem Half.open_mask (h : B.Half A P Q r) (hr : ReflexiveSpace E)
    (ha : Settles U a A) (hs : r < s) : ∀ᶠ i in U, B.Half (a i) P Q s := by
  by_contra hn
  have hh := Ultrafilter.eventually_not.mpr hn
  unfold Half at hh
  push Not at hh
  obtain ⟨c,hc⟩ := large_witness hh
  obtain ⟨C,ht⟩ := Settles.limit U c
  have hsub := ht.subset ha (hc.mono fun _ hi ↦ hi.1)
  have he := (B.moving_val hr P ht).sub (B.moving_val hr (pt Q.x) (ha.diff ht).compl)
  exact hs.not_ge ((ge_of_tendsto he (hc.mono fun _ hi ↦ hi.2.le)).trans (h C hsub))

theorem Good.global (h : B.Good A P Q r) (hr : ReflexiveSpace E) : B.gap P Q ≤ r := by
  obtain ⟨V,b,hb,hb'⟩ := Settles.finite_approx A
  apply le_of_forall_pos_le_add
  intro ε hε
  have hs := lt_add_of_pos_right r hε
  obtain ⟨i,hi,hj⟩ := ((h.left.open_mask hr hb hs).and (h.right.open_mask hr hb hs)).exists
  apply B.gap_le (hb' i).1
  exact ⟨hi,hj,fun w hw ↦ (h.test w (B.space_mono (hb' i).2 hw)).trans hs.le⟩

theorem gap_upper (B : Bands E) (hr : ReflexiveSpace E) (x y : E) :
    B.gap (pt x) (pt y) ≤ ‖x-y‖ := (B.all_coordinates x y).global hr

theorem Half.vary_left (h : B.Half A P Q r) (hr : ReflexiveSpace E)
    (hp : Approaches U X P) (ha : A.Finite) (hs : r < s) :
    ∀ᶠ i in U, B.Half A (pt (X i)) Q s := by
  have hf : A.powerset.Finite := ha.powerset
  exact hf.eventually_all.mpr fun C hc ↦
    (((B.finite_test hr hp (ha.subset hc)).sub_const (B.valAt (pt Q.x) (A \ C)ᶜ)).eventually_lt_const
      ((h C hc).trans_lt hs)).mono (fun _ hi ↦ hi.le)

theorem Half.vary_right (h : B.Half A Q P r) (hp : Approaches U X P)
    (ha : A.Finite) (hs : r < s) : ∀ᶠ i in U, B.Half A Q (pt (X i)) s := by
  have hf : A.powerset.Finite := ha.powerset
  exact hf.eventually_all.mpr fun C hc ↦
    (((B.complementary_test hp (A := A \ C) ha.diff).const_sub (B.valAt Q C)).eventually_lt_const
      ((h C hc).trans_lt hs)).mono (fun _ hi ↦ hi.le)

theorem Good.vary_anchors (h : B.Good A P Q r) (hp : Approaches U X P)
    (ha : A.Finite) (hs : r < s) :
    ∀ᶠ i in U, ∀ w ∈ B.space A, anchor (pt (X i)) Q w ≤ s := by
  by_contra hn
  have hh := Ultrafilter.eventually_not.mpr hn
  push Not at hh
  obtain ⟨w,hw⟩ := large_witness hh
  obtain ⟨M,_,hM⟩ := hp.bounded
  have hb : ∀ᶠ i in U, w i ∈ B.space A ∧ ‖w i‖ ≤ 5 * (M + Q.F 0) := by
    filter_upwards [hw] with i hi
    refine ⟨hi.1,le_of_not_gt (fun hl ↦ ?_)⟩
    have hu := far_anchor (pt (X i)) Q (w i) (by rw [pt_zero]; linarith [hM i])
    exact ((h.nonneg.trans hs.le).trans_lt hi.2).ne' hu
  classical
  let W := fun i ↦ if w i ∈ B.space A ∧ ‖w i‖ ≤ 5 * (M + Q.F 0) then w i else 0
  have ha' (i : J) : W i ∈ B.space A ∧ ‖W i‖ ≤ 5 * (M + Q.F 0) := by
    unfold W
    split
    · assumption
    · exact ⟨(B.space _).zero_mem,by rw [norm_zero]; linarith [Q.nonneg 0]⟩
  obtain ⟨u,hu,ht⟩ := B.finite_limit U ha (f := W) (fun i ↦ (ha' i).1) (fun i ↦ (ha' i).2)
  have hc := anchor_cont (P := fun i ↦ pt (X i)) (Q := P) Q hp.value ht
  apply hs.not_ge
  apply le_trans _ (h.test u hu)
  apply ge_of_tendsto hc
  filter_upwards [hb,hw] with i hi hj
  rw [show W i = w i from if_pos hi]
  exact hj.2.le

theorem Good.fixed (h : B.Good A P Q r) (hr : ReflexiveSpace E) (hp : Approaches U X P)
    (ha : A.Finite) (hs : r < s) : ∀ᶠ i in U, B.gap (pt (X i)) Q ≤ s := by
  filter_upwards [h.left.vary_left hr hp ha hs, h.right.vary_right hp ha hs,
    h.vary_anchors hp ha hs] with i hi hj hk
  exact B.gap_le ha ⟨hi,hj,hk⟩

end Kalton.Bands
