import Kalton.Basic

/-!
# Nested finite covers with distinguished points

The children of a cell form a cover of it. One child retains the distinguished
point, making that evaluation available at every later stage.
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace

namespace Kalton

variable (K : Type*) [TopologicalSpace K]

structure Cell where
  carrier : Set K
  point : K
  mem : point ∈ carrier
  closed : IsClosed carrier

structure Level where
  cells : Set (Cell K)
  finite : cells.Finite
  cover : ∀ f : K, ∃ c ∈ cells, f ∈ c.carrier

variable {K}
namespace Level

def Refines (L M : Level K) : Prop :=
  ∀ c ∈ L.cells,
    (∃ d ∈ M.cells, d.point = c.point) ∧
    ∀ f ∈ c.carrier, ∃ d ∈ M.cells, f ∈ d.carrier ∧ d.carrier ⊆ c.carrier

theorem Refines.refl (L : Level K) : Refines L L := by
  intro c hc
  exact ⟨⟨c, hc, rfl⟩, fun _ h ↦ ⟨c, hc, h, Subset.rfl⟩⟩

theorem Refines.trans {L M N : Level K} (h : Refines L M) (g : Refines M N) :
    Refines L N := by
  intro c hc
  constructor
  · obtain ⟨d, hd, he⟩ := (h c hc).1
    obtain ⟨b, hb, hj⟩ := (g d hd).1
    exact ⟨b, hb, hj.trans he⟩
  · intro f hf
    obtain ⟨d, hd, hfd, hdc⟩ := (h c hc).2 f hf
    obtain ⟨b, hb, hfb, hbd⟩ := (g d hd).2 f hfd
    exact ⟨b, hb, hfb, hbd.trans hdc⟩

def Fits (L : Level K) (U : K → Set K) : Prop :=
  ∀ c ∈ L.cells, c.carrier ⊆ U c.point

variable [CompactSpace K] [T2Space K]

theorem children (c : Cell K) (U : K → Set K) (hU : ∀ g, U g ∈ 𝓝 g) :
    ∃ B : Set (Cell K), B.Finite ∧
      (∃ d ∈ B, d.point = c.point) ∧
      (∀ f ∈ c.carrier, ∃ d ∈ B, f ∈ d.carrier ∧ d.carrier ⊆ c.carrier) ∧
      ∀ d ∈ B, d.carrier ⊆ U d.point := by
  choose V hV hcl hsub using fun g ↦ exists_mem_nhds_isClosed_subset (hU g)
  have hc : c.carrier ⊆ ⋃ g ∈ c.carrier, interior (V g) := by
    intro g hg
    exact mem_iUnion₂.mpr ⟨g, hg, mem_interior_iff_mem_nhds.mpr (hV g)⟩
  obtain ⟨W, hw, hwf, hwc⟩ := c.closed.isCompact.elim_finite_subcover_image
    (c := fun g ↦ interior (V g)) (fun _ _ ↦ isOpen_interior) hc
  let D : c.carrier → Cell K := fun g ↦
    ⟨c.carrier ∩ V g, g, ⟨g.property, mem_of_mem_nhds (hV g)⟩, c.closed.inter (hcl g)⟩
  let Z := (Subtype.val : c.carrier → K) ⁻¹' (insert c.point W)
  have hz : Z.Finite := (hwf.insert c.point).preimage Subtype.val_injective.injOn
  refine ⟨D '' Z, hz.image D, ?_, ?_, ?_⟩
  · let g : c.carrier := ⟨c.point, c.mem⟩
    exact ⟨D g, ⟨g, Set.mem_insert _ _, rfl⟩, rfl⟩
  · intro f hf
    obtain ⟨g, hg, hv⟩ := mem_iUnion₂.mp (hwc hf)
    let w : c.carrier := ⟨g, hw hg⟩
    exact ⟨D w, ⟨w, Set.mem_insert_of_mem _ hg, rfl⟩,
      ⟨hf, interior_subset hv⟩, inter_subset_left⟩
  · rintro _ ⟨g, _, rfl⟩ f hf
    exact hsub g hf.2

theorem refine_exists (L : Level K) (U : K → Set K) (hU : ∀ g, U g ∈ 𝓝 g) :
    ∃ M : Level K, Refines L M ∧ Fits M U := by
  choose B hfin hmem hcov hfit using fun c : Cell K ↦ children c U hU
  let T := ⋃ c ∈ L.cells, B c
  have ht (c : Cell K) (hc : c ∈ L.cells) : B c ⊆ T := fun _ h ↦ mem_iUnion₂.mpr ⟨c,hc,h⟩
  have hcov' : ∀ f : K, ∃ b ∈ T, f ∈ b.carrier := by
    intro f
    obtain ⟨c, hc, hf⟩ := L.cover f
    obtain ⟨b, hb, hfb, _⟩ := hcov c f hf
    exact ⟨b, ht c hc hb, hfb⟩
  refine ⟨⟨T, L.finite.biUnion (fun c _ ↦ hfin c), hcov'⟩, ?_, ?_⟩
  · intro c hc
    constructor
    · obtain ⟨b, hb, he⟩ := hmem c
      exact ⟨b, ht c hc hb, he⟩
    · intro f hf
      obtain ⟨b, hb, hfb, hbc⟩ := hcov c f hf
      exact ⟨b, ht c hc hb, hfb, hbc⟩
  · intro b hb
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.mp (show b ∈ T from hb)
    exact hfit c b h

variable [Nonempty K]

theorem system (U : ℕ → K → Set K) (hU : ∀ n g, U n g ∈ 𝓝 g) :
    ∃ L : ℕ → Level K, (∀ a b, a ≤ b → Refines (L a) (L b)) ∧ ∀ n, Fits (L n) (U n) := by
  classical
  let c : Cell K := ⟨univ, Classical.arbitrary K, mem_univ _, isClosed_univ⟩
  let root : Level K := ⟨{c}, finite_singleton _, fun f ↦ ⟨c, rfl, mem_univ _⟩⟩
  choose F hr hf using fun n (L : Level K) ↦ refine_exists L (U n) (hU n)
  let L : ℕ → Level K := Nat.rec (F 0 root) (fun n M ↦ F (n + 1) M)
  have hstep (n) : Refines (L n) (L (n+1)) := hr (n+1) (L n)
  refine ⟨L, ?_, ?_⟩
  · intro a b hab
    induction hab with
    | refl => exact Refines.refl _
    | step hn ih => exact ih.trans (hstep _)
  · rintro (_|n)
    · exact hf 0 root
    · exact hf (n+1) (L n)

end Level
end Kalton
