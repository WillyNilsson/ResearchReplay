import Perfect.Refine

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

def tower_ok (F : ℕ → Finset Patch) : Prop :=
  ∀ n : ℕ, refines (F n) (F (n+1)) (1/((n:ℝ)+1))

def kernel (F : ℕ → Finset Patch) (θ : Params) : Set ℝ :=
  ⋂ n, fiber (F n) θ

theorem descendant {F : ℕ → Finset Patch} (h : tower_ok F) {θ : Params}
    {n : ℕ} {C : Patch} (hC : C ∈ F n) (hθ : θ ∈ C.Q)
    {k : ℕ} (hk : n ≤ k) :
    ∃ D ∈ F k, θ ∈ D.Q ∧ D.P ⊆ C.P := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨C,hC,hθ,Subset.rfl⟩
  | succ k _ ih =>
    obtain ⟨D,hD,hd,hs⟩ := ih
    obtain ⟨E,hE,_,_,he,_,hsub,_⟩ := (h k).2 D hD θ hd
    exact ⟨E,hE,he,hsub.trans hs⟩

theorem survives {F : ℕ → Finset Patch} (h : tower_ok F) {θ : Params}
    {n : ℕ} {C : Patch} (hC : C ∈ F n) (hθ : θ ∈ C.Q) :
    ∃ a ∈ C.P, a ∈ kernel F θ := by
  let t (j : ℕ) := fiber (F j) θ ∩ C.P
  have tc : ∀ j, IsCompact (t j) := fun j ↦ (fiber_compact (F j) θ).inter C.pc
  have td : ∀ j, t (j+1) ⊆ t j :=
    fun j ↦ inter_subset_inter ((h j).fiber_subset θ) Subset.rfl
  have tn : ∀ j, (t j).Nonempty := by
    intro j
    rcases le_total n j with hl|hl
    · obtain ⟨D,hD,hθ',hD'⟩ := descendant h hC hθ hl
      obtain ⟨a,ha⟩ := D.pn
      exact ⟨a,mem_fiber.mpr ⟨D,hD,hθ',ha⟩,hD' ha⟩
    · have hanti : Antitone t := antitone_nat_of_succ_le td
      obtain ⟨a,ha⟩ := C.pn
      exact ⟨a,hanti hl ⟨mem_fiber.mpr ⟨C,hC,hθ,ha⟩,ha⟩⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t td tn (tc 0) (fun j ↦ (tc j).isClosed)
  exact ⟨a,(mem_iInter.mp ha 0).2,mem_iInter.mpr fun j ↦ (mem_iInter.mp ha j).1⟩

theorem small_one {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, 1/((n:ℝ)+1) < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have he := (div_lt_iff₀ hd).mp hn
  exact ⟨n,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem kernel_perfect {F : ℕ → Finset Patch} (h : tower_ok F) (θ : Params) :
    Perfect (kernel F θ) := by
  refine ⟨isClosed_iInter (fun j ↦ (fiber_compact (F j) θ).isClosed),?_⟩
  rw [preperfect_iff_nhds]
  intro a ha U hU
  obtain ⟨δ,hd,hb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n,hn⟩ := small_one hd
  obtain ⟨C,hC,hθ,ha'⟩ := mem_fiber.mp (mem_iInter.mp ha (n+1))
  have hs : C.P ⊆ U := by
    intro b hb'
    exact hb (Metric.mem_ball.mpr (((h n).1 C hC).1 b hb' a ha' |>.trans hn))
  obtain ⟨D,hD,E,hE,hθd,hθe,hd',he',hde⟩ := (h (n+1)).2 C hC θ hθ
  obtain ⟨b,hb',hbk⟩ := survives h hD hθd
  obtain ⟨c,hc',hck⟩ := survives h hE hθe
  by_cases hba : b = a
  · have hbc : b ≠ c := fun hc ↦ Set.disjoint_left.mp hde hb' (hc.symm ▸ hc')
    exact ⟨c,⟨hs (he' hc'),hck⟩,by rw [← hba]; exact hbc.symm⟩
  · exact ⟨b,⟨hs (hd' hb'),hbk⟩,hba⟩

theorem kernel_image {F : ℕ → Finset Patch} (h : tower_ok F)
    {C : Patch} (hF : F 0 = {C}) {θ : Params} (hθ : θ ∈ C.Q) :
    Perfect (aff θ '' kernel F θ) ∧ (aff θ '' kernel F θ).Nonempty ∧
    (aff θ '' kernel F θ) ⊆ (aff θ '' C.P) ∩ ⋂ n, picture (F n) := by
  have hp := kernel_perfect h θ
  have hs : kernel F θ ⊆ C.P := by
    intro a ha
    obtain ⟨D,hD,_,ha'⟩ := mem_fiber.mp (mem_iInter.mp ha 0)
    rw [hF,Finset.mem_singleton] at hD
    exact hD ▸ ha'
  have hc := C.pc.of_isClosed_subset hp.closed hs
  have hi : Function.Injective (aff θ) :=
    fun _ _ he ↦ mul_left_cancel₀ (C.qn θ hθ) (add_left_cancel he)
  obtain ⟨a,_,ha⟩ := survives h (n := 0) (C := C) (by simp [hF]) hθ
  refine ⟨⟨(hc.image (aff_at θ)).isClosed,keep_preperfect hp.acc (aff_at θ) hi⟩,
    ⟨aff θ a,mem_image_of_mem _ ha⟩, subset_inter (image_mono hs) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact mem_iInter.mpr fun n ↦ mem_picture (mem_iInter.mp hx n)

end PerfectCopies
