import Perfect.Family

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

/-- A compact set of parameters, together with a perfect piece of the pattern. -/
structure Patch where
  Q : Set Params
  qc : IsCompact Q
  qn : ∀ θ ∈ Q, θ.2 ≠ 0
  P : Set ℝ
  pc : IsCompact P
  pp : Preperfect P
  pn : P.Nonempty

def Patch.pic (C : Patch) : Set ℝ :=
  (fun z : Params × ℝ ↦ aff z.1 z.2) '' (C.Q ×ˢ C.P)

theorem Patch.compact_pic (C : Patch) : IsCompact C.pic :=
  (C.qc.prod C.pc).image aff_continuous

def inside (D C : Patch) : Prop := D.Q ⊆ C.Q ∧ D.P ⊆ C.P

def tiny (D : Patch) (δ : ℝ) : Prop :=
  ∀ a ∈ D.P, ∀ b ∈ D.P, dist a b < δ

def picture (F : Finset Patch) : Set ℝ := ⋃ C ∈ F, C.pic

def fiber (F : Finset Patch) (θ : Params) : Set ℝ := ⋃ C ∈ F, ⋃ _ : θ ∈ C.Q, C.P

theorem mem_fiber {F : Finset Patch} {θ : Params} {a : ℝ} :
    a ∈ fiber F θ ↔ ∃ C ∈ F, θ ∈ C.Q ∧ a ∈ C.P := by
  simp [fiber,and_left_comm,and_comm]

theorem fiber_compact (F : Finset Patch) (θ : Params) : IsCompact (fiber F θ) :=
  F.finite_toSet.isCompact_biUnion (fun C _ ↦ isCompact_iUnion (fun _ ↦ C.pc))

theorem picture_compact (F : Finset Patch) : IsCompact (picture F) :=
  F.finite_toSet.isCompact_biUnion (fun C _ ↦ C.compact_pic)

theorem mem_picture {F : Finset Patch} {θ : Params} {a : ℝ} (ha : a ∈ fiber F θ) :
    aff θ a ∈ picture F := by
  obtain ⟨C,hC,hθ,ha⟩ := mem_fiber.mp ha
  exact mem_iUnion.mpr ⟨C,mem_iUnion.mpr ⟨hC,⟨(θ,a),⟨hθ,ha⟩,rfl⟩⟩⟩

/-- The second clause preserves two disjoint descendants for every parameter. -/
def refines (F G : Finset Patch) (δ : ℝ) : Prop :=
  (∀ D ∈ G, tiny D δ ∧ ∃ C ∈ F, inside D C) ∧
  ∀ C ∈ F, ∀ θ ∈ C.Q,
   ∃ D ∈ G, ∃ E ∈ G, θ ∈ D.Q ∧ θ ∈ E.Q ∧ D.P ⊆ C.P ∧ E.P ⊆ C.P ∧ Disjoint D.P E.P

theorem refines.pic_subset {F G : Finset Patch} {δ : ℝ} (h : refines F G δ) :
    picture G ⊆ picture F := by
  refine iUnion₂_subset fun D hD ↦ ?_
  obtain ⟨C,hC,hc⟩ := (h.1 D hD).2
  exact subset_iUnion₂_of_subset C hC (image_mono (prod_mono hc.1 hc.2))

theorem refines.fiber_subset {F G : Finset Patch} {δ : ℝ} (h : refines F G δ)
    (θ : Params) : fiber G θ ⊆ fiber F θ := by
  intro a ha
  obtain ⟨D,hD,hθ,ha⟩ := mem_fiber.mp ha
  obtain ⟨C,hC,hc⟩ := (h.1 D hD).2
  exact mem_fiber.mpr ⟨C,hC,hc.1 hθ,hc.2 ha⟩

open scoped Classical

theorem refines.union {F G F' G' : Finset Patch} {δ : ℝ} (h : refines F G δ)
    (h' : refines F' G' δ) : refines (F ∪ F') (G ∪ G') δ := by
  constructor
  · intro D hD
    rcases Finset.mem_union.mp hD with hg|hg
    · obtain ⟨ht,C,hC,hc⟩ := h.1 D hg
      exact ⟨ht,C,Finset.mem_union.mpr (.inl hC),hc⟩
    · obtain ⟨ht,C,hC,hc⟩ := h'.1 D hg
      exact ⟨ht,C,Finset.mem_union.mpr (.inr hC),hc⟩
  · intro C hC θ hθ
    rcases Finset.mem_union.mp hC with hf|hf
    · obtain ⟨D,hD,E,hE,hde⟩ := h.2 C hf θ hθ
      exact ⟨D,Finset.mem_union.mpr (.inl hD),E,Finset.mem_union.mpr (.inl hE),hde⟩
    · obtain ⟨D,hD,E,hE,hde⟩ := h'.2 C hf θ hθ
      exact ⟨D,Finset.mem_union.mpr (.inr hD),E,Finset.mem_union.mpr (.inr hE),hde⟩

theorem picture_union (F G : Finset Patch) : picture (F ∪ G) = picture F ∪ picture G := by
  ext x
  simp only [picture, mem_iUnion, Finset.mem_union, mem_union, exists_prop]
  constructor
  · rintro ⟨C,hC,h⟩
    rcases hC with hC|hC
    · exact .inl ⟨C,hC,h⟩
    · exact .inr ⟨C,hC,h⟩
  · rintro (⟨C,hC,h⟩|⟨C,hC,h⟩)
    · exact ⟨C,.inl hC,h⟩
    · exact ⟨C,.inr hC,h⟩

end PerfectCopies
