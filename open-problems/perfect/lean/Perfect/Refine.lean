import Perfect.Patch

open Set MeasureTheory Filter Topology
open scoped Classical
noncomputable section

namespace PerfectCopies

private def good (D C : Patch) (H : Set ℝ) (δ : ℝ) : Prop :=
  inside D C ∧ tiny D δ ∧ D.pic ⊆ H

private theorem neighbors (C : Patch) {θ : Params} {a : ℝ} (ha : a ∈ C.P)
    {H : Set ℝ} (hH : IsOpen H) (h : aff θ a ∈ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 θ, ∃ D E : Patch, good D C H δ ∧ good E C H δ ∧
      Disjoint D.P E.P ∧ ∀ φ ∈ U, φ ∈ C.Q → φ ∈ D.Q ∧ φ ∈ E.Q := by
  let f (z : Params × ℝ) := aff z.1 z.2
  have hf : f ⁻¹' H ∈ 𝓝 (θ,a) := (hH.preimage aff_continuous).mem_nhds h
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hf
  obtain ⟨W,hW,cW,sW⟩ := exists_mem_nhds_isClosed_subset hU
  have hb : Metric.ball a (δ/2) ∈ 𝓝 a := Metric.ball_mem_nhds a (by positivity)
  obtain ⟨Y,hY,cY,sY⟩ := exists_mem_nhds_isClosed_subset (inter_mem hV hb)
  obtain ⟨Z,hZ,oZ,aZ⟩ := mem_nhds_iff.mp hY
  obtain ⟨hp,hn⟩ := (show Perfect C.P from ⟨C.pc.isClosed,C.pp⟩).closure_nhds_inter a ha aZ oZ
  let R := closure (Z ∩ C.P)
  have hc : R ⊆ C.P := closure_minimal inter_subset_right C.pc.isClosed
  have hs : R ⊆ V ∩ Metric.ball a (δ/2) :=
    (closure_minimal (inter_subset_left.trans hZ) cY).trans sY
  have create : ∀ L : Set ℝ, Perfect L → L.Nonempty → L ⊆ R →
      ∃ D : Patch, good D C H δ ∧ D.P = L ∧ D.Q = W ∩ C.Q := by
    intro L hL hnL hsL
    have hl := hsL.trans hc
    let D : Patch := ⟨W ∩ C.Q,C.qc.inter_left cW, fun φ hφ ↦ C.qn φ hφ.2, L,
      C.pc.of_isClosed_subset hL.closed hl,hL.acc,hnL⟩
    refine ⟨D,⟨⟨inter_subset_right,hl⟩,?_,?_⟩,rfl,rfl⟩
    · intro u hu v hv
      have hu' := Metric.mem_ball.mp (hs (hsL hu)).2
      have hv' := Metric.mem_ball.mp (hs (hsL hv)).2
      linarith [dist_triangle_right u v a]
    · rintro _ ⟨⟨φ,u⟩,⟨hφ,hu⟩,rfl⟩
      exact hUV ⟨sW hφ.1,(hs (hsL hu)).1⟩
  obtain ⟨L,M,⟨pL,nL,tL⟩,⟨pM,nM,tM⟩,hd⟩ := hp.splitting hn
  obtain ⟨D,gD,eD,qD⟩ := create L pL nL tL
  obtain ⟨E,gE,eE,qE⟩ := create M pM nM tM
  refine ⟨W,hW,D,E,gD,gE,by rwa [eD,eE],?_⟩
  intro φ hφ hc'
  rw [qD,qE]
  exact ⟨⟨hφ,hc'⟩,⟨hφ,hc'⟩⟩

private theorem next_patch (C : Patch) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ G : Finset Patch, refines {C} G δ ∧ μ.real (picture G) < ε := by
  obtain ⟨H,ho,hq,hh⟩ := open_family C.pp C.pn C.qc C.qn μ hε
  choose a ha hy using hh
  choose U hU D E gD gE hd ht using
    fun θ hθ ↦ neighbors C (ha θ hθ) ho (hy θ hθ) hδ
  obtain ⟨s,hs⟩ := C.qc.elim_nhds_subcover' U hU
  let G := s.biUnion fun θ ↦ ({D θ.val θ.property, E θ.val θ.property} : Finset Patch)
  have hg : ∀ F ∈ G, good F C H δ := by
    intro F hF
    obtain ⟨θ,_,he⟩ := Finset.mem_biUnion.mp hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact gD _ _
    · exact gE _ _
  refine ⟨G,⟨fun F hF ↦ ⟨(hg _ hF).2.1, C, by simp,(hg _ hF).1⟩,?_⟩,?_⟩
  · intro F hF φ hφ
    have e := Finset.mem_singleton.mp hF
    subst F
    obtain ⟨θ,hθ,hc⟩ := mem_iUnion₂.mp (hs hφ)
    have h := ht θ.val θ.property φ hc hφ
    refine ⟨D θ.val θ.property,Finset.mem_biUnion.mpr ⟨θ,hθ,by simp⟩,
      E θ.val θ.property,Finset.mem_biUnion.mpr ⟨θ,hθ,by simp⟩,h.1,h.2,
      (gD _ _).1.2,(gE _ _).1.2,hd _ _⟩
  · exact lt_of_le_of_lt (measureReal_mono (iUnion₂_subset fun F hF ↦ (hg F hF).2.2)) hq

theorem next_family (F : Finset Patch) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ G : Finset Patch, refines F G δ ∧ μ.real (picture G) < ε := by
  induction F using Finset.induction_on generalizing ε with
  | empty => exact ⟨∅,by simp [refines],by simpa [picture] using hε⟩
  | @insert C F _ ih =>
    obtain ⟨G,hG,hg⟩ := next_patch C μ hδ (by positivity : 0 < ε/2)
    obtain ⟨U,hU,hu⟩ := ih (by positivity : 0 < ε/2)
    refine ⟨G ∪ U,by simpa using hG.union hU,?_⟩
    rw [picture_union]
    exact lt_of_le_of_lt (measureReal_union_le _ _) (by linarith)

theorem tower (C : Patch) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ F : ℕ → Finset Patch, F 0 = {C} ∧ ∀ n : ℕ,
      refines (F n) (F (n+1)) (1/((n:ℝ)+1)) ∧ μ.real (picture (F (n+1))) < 1/((n:ℝ)+1) := by
  choose step hstep using fun (n : ℕ) (F : Finset Patch) ↦
    next_family F μ (by positivity : 0 < 1/((n:ℝ)+1)) (by positivity : 0 < 1/((n:ℝ)+1))
  let F : ℕ → Finset Patch := Nat.rec {C} step
  exact ⟨F,rfl,fun n ↦ hstep n (F n)⟩

end PerfectCopies
