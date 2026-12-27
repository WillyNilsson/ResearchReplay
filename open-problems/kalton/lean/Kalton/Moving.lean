import Kalton.LevelLimits

/-!
# Moving masks and the common iterated value

For the forward inequality freeze a finite subset of the limiting mask.
For the reverse inequality freeze the finite set removed from that mask.
This asymmetric choice is the point of the two kinds of terms in Half.
-/
noncomputable section
open Set Filter Topology
namespace Kalton.Bands
open Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} {U : Ultrafilter J} {X : J → E}
variable {B : Bands E} {a : J → Set B.I} {A : Set B.I}
variable {P Q : Profile E} {r : ℝ}

theorem moving_forward (hr : ReflexiveSpace E) (hp : Approaches U X P) (ha : Settles U a A)
    (h : ∀ᶠ i in U, B.Good (a i) (pt (X i)) Q r) : B.Half A P Q r := by
  have hh (C : Set B.I) (hf : C.Finite) (hs : C ⊆ A) :
      B.valAt P C - B.valAt (pt Q.x) (A \ C)ᶜ ≤ r := by
    have hu := (B.finite_test hr hp hf).sub
      (B.moving_val hr (pt Q.x) (ha.diff (Settles.const U C)).compl)
    apply le_of_tendsto hu
    filter_upwards [h,ha.below hf hs] with i hi hj
    exact hi.left C hj
  intro C hc
  obtain ⟨V,b,hb,hb'⟩ := Settles.finite_approx C
  have ht := (B.moving_val hr P hb).sub
    (B.moving_val hr (pt Q.x) ((Settles.const V A).diff hb).compl)
  exact le_of_tendsto ht (Eventually.of_forall
    fun i ↦ hh (b i) (hb' i).1 ((hb' i).2.trans hc))

theorem moving_reverse (hr : ReflexiveSpace E) (hp : Approaches U X P) (ha : Settles U a A)
    (h : ∀ᶠ i in U, B.Good (a i) (pt (X i)) Q r) : B.Half A Q P r := by
  have hh (D : Set B.I) (hf : D.Finite) (hs : D ⊆ A) :
      B.valAt Q (A \ D) - B.valAt (pt P.x) Dᶜ ≤ r := by
    have hu := (B.moving_val hr Q (ha.diff (Settles.const U D))).sub (B.complementary_test hp hf)
    apply le_of_tendsto hu
    filter_upwards [h,ha.below hf hs] with i hi hj
    have he := hi.right (a i \ D) diff_subset
    have hd : a i \ (a i \ D) = D := by
      ext k
      exact ⟨fun hk ↦ not_not.mp (fun hn ↦ hk.2 ⟨hk.1,hn⟩), fun hk ↦
        ⟨hj hk,fun hl ↦ hl.2 hk⟩⟩
    rw [hd] at he
    exact he
  intro C hc
  obtain ⟨V,b,hb,hb'⟩ := Settles.finite_approx (A \ C)
  have ht := (B.moving_val hr Q ((Settles.const V A).diff hb)).sub
    (B.moving_val hr (pt P.x) hb.compl)
  have he : A \ (A \ C) = C := by
    ext k
    exact ⟨fun hk ↦ not_not.mp (fun hn ↦ hk.2 ⟨hk.1,hn⟩), fun hk ↦
      ⟨hc hk,fun hl ↦ hl.2 hk⟩⟩
  rw [he] at ht
  exact le_of_tendsto ht (Eventually.of_forall
    fun i ↦ hh (b i) (hb' i).1 ((hb' i).2.trans diff_subset))

theorem moving_tests (hp : Approaches U X P) (ha : Settles U a A)
    (h : ∀ᶠ i in U, B.Good (a i) (pt (X i)) Q r) (w : E) (hw : w ∈ B.space A) :
    anchor P Q w ≤ r := by
  have hh (z : E) (hz : z ∈ B.finitely A) : anchor P Q z ≤ r := by
    obtain ⟨D,hf,hs,hm⟩ := hz
    have ht := anchor_cont (P := fun i ↦ pt (X i)) (Q := P) Q hp.value
      (w := fun _ ↦ z) tendsto_const_nhds
    apply le_of_tendsto ht
    filter_upwards [h,ha.below hf hs] with i hi hj
    exact hi.test z (B.space_mono hj hm)
  have he (S : Profile E) : Continuous S.F := by
    have hl : LipschitzWith 1 S.F := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
      have h' := S.short v u
      rw [norm_sub_rev] at h'
      exact abs_le.mpr ⟨by linarith,by linarith [S.short u v]⟩
    exact hl.continuous
  have hf : Continuous (anchor P Q) := by
    have ht (S : Profile E) : Continuous (radius S) :=
      continuous_const.max (continuous_const.sub (continuous_norm.div_const _))
    exact (continuous_const.max ((he P).sub (he Q)).abs).min ((ht P).add (ht Q))
  exact closure_minimal (t := {z | anchor P Q z ≤ r}) (fun z hz ↦ hh _ hz)
    (isClosed_le hf continuous_const) (B.dense_finitely hw)

theorem exchange (B : Bands E) (hr : ReflexiveSpace E) (hp : Approaches U X P) (Q : Profile E) :
    Tendsto (fun i ↦ B.gap (pt (X i)) Q) U (𝓝 (B.gap P Q)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hh
    obtain ⟨s,hs,hs'⟩ := exists_between hh
    by_contra hn
    have hu := Ultrafilter.eventually_not.mpr hn
    obtain ⟨a,ha⟩ := large_witness (hu.mono fun i hi ↦
      B.near_level (P := pt (X i)) (Q := Q) ((le_of_not_gt hi).trans_lt hs))
    obtain ⟨A,hA⟩ := Settles.limit U a
    have hg := ha.mono (fun _ hi ↦ hi.2)
    have h : B.Good A P Q s := ⟨moving_forward hr hp hA hg,
      moving_reverse hr hp hA hg,moving_tests hp hA hg⟩
    exact hs'.not_ge (h.global hr)
  · intro r hh
    obtain ⟨s,hs,hs'⟩ := exists_between hh
    obtain ⟨t,ht,ht'⟩ := exists_between hs
    obtain ⟨A,hf,h⟩ := B.near_level ht
    exact (h.fixed hr hp hf ht').mono (fun _ hi ↦ hi.trans_lt hs')

end Kalton.Bands
