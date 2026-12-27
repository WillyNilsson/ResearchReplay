import Brass.Panel

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tube (s : Finset E) (x u : E) := s.filter (fun y => Along u (y-x))
def Cap (s : Finset E) := ∀ x u : E, #(tube s x u) ≤ 3
def Clean (s d : Finset E) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
  ∀ u ∈ d, ¬ Along u (y-x)

variable {s t d : Finset E} {x y z u : E}

theorem Cap.sub (h : Cap s) (st : t ⊆ s) : Cap t := by
  intro x u
  exact (card_le_card (filter_subset_filter _ st)).trans (h x u)

theorem Cap.triangle (h : Cap s) (n : 3 < #s) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, y ≠ x ∧ ¬ Along (y-x) (z-x) := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < #s by omega)
  have f : ∃ z ∈ s, ¬ Along (y-x) (z-x) := by
    by_contra! e
    have sub : s ⊆ tube s x (y-x) := fun z hz => mem_filter.mpr ⟨hz,e _ hz⟩
    exact n.not_ge ((card_le_card sub).trans (h _ _))
  obtain ⟨z,hz,nz⟩ := f
  exact ⟨x,hx,y,hy,z,hz,ne.symm,nz⟩

theorem Cap.avoid (h : Cap s) (n : 32 ≤ #s) (k : ℕ) (b : k ≤ 4) (m : #d ≤ 3) :
    ∃ t ⊆ s, #t = k ∧ Clean t d := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp [Clean]⟩
  | succ k ih =>
    obtain ⟨t,sub,e,g⟩ := ih (by omega)
    let w := t.biUnion (fun x => d.biUnion (tube s x))
    have c : #w ≤ #t * 9 := by
      apply card_biUnion_le_card_mul
      intro x _
      exact (card_biUnion_le_card_mul d (tube s x) 3 (fun _ _ => h _ _)).trans (by omega)
    have a := card_union_le t w
    have cc : 0 < #(s \ (t ∪ w)) := by
      have f := card_le_card_sdiff_add_card (s:=s) (t:=t ∪ w)
      omega
    obtain ⟨x,hx⟩ := card_pos.mp cc
    obtain ⟨xs,nx⟩ := mem_sdiff.mp hx
    have nt : x ∉ t := fun ht => nx (mem_union_left _ ht)
    have good : ∀ y ∈ t, ∀ u ∈ d, ¬ Along u (x-y) := by
      intro y hy u hu al
      exact nx (mem_union_right _ (mem_biUnion.mpr
        ⟨y,hy,mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨xs,al⟩⟩⟩))
    refine ⟨insert x t,insert_subset xs sub,by rw [card_insert_of_notMem nt,e],?_⟩
    intro y hy z hz ne u hu
    rcases mem_insert.mp hy with rfl|yt <;> rcases mem_insert.mp hz with rfl|zt
    · contradiction
    · exact fun hz => good _ zt _ hu hz.rev
    · exact good _ yt _ hu
    · exact g _ yt _ zt ne _ hu

theorem separate_of_avoid (st : Across s t) (hs : Close s) (ht : Close t)
    (hy : y ∈ t) (hz : z ∈ t) (ne : y ≠ z)
    (avoid : ∀ x ∈ s, ∀ x' ∈ s, x ≠ x' → ¬ Along (z-y) (x'-x)) :
    Separate s y z := by
  intro x hx x' hx' diff
  apply (st.rect hs ht hx hx' hy hz).tri diff
  intro a
  exact avoid _ hx _ hx' diff (a.symm (sub_ne_zero.mpr ne.symm))

theorem Across.cap_faces (dim : finrank ℝ E = 3) (st : Across s t) (hs : Close s) (ht : Close t)
    {V : Finset E} (a : s ⊆ V) (b : t ⊆ V) (cs : Cap s) (ct : Cap t)
    (ns : 32 ≤ #s) (nt : 32 ≤ #t)
    (full : ∀ x ∈ s, ∀ y ∈ t, Face V x y) : False := by
  obtain ⟨x,hx,y,hy,z,hz,ne,nz⟩ := ct.triangle (by omega)
  let d := ({y-x,z-x,z-y}:Finset E)
  have cd : #d ≤ 3 := by
    unfold d
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)
  obtain ⟨r,sub,c,g⟩ := cs.avoid ns 4 le_rfl cd
  have rt : Across r t := fun _ h => st _ (sub h)
  have cr : Close r := fun _ h _ j => hs _ (sub h) _ (sub j)
  have zx : x ≠ z := by intro e; exact nz (by simp [e])
  have zy : y ≠ z := by intro e; exact nz (by simp [e])
  exact no_panel V (sub.trans a) (by omega) dim (b hx) (b hy) (b hz) ne nz
    (separate_of_avoid rt cr ht hx hy ne.symm (fun _ h _ j r => g _ h _ j r _ (by simp [d])))
    (separate_of_avoid rt cr ht hx hz zx (fun _ h _ j r => g _ h _ j r _ (by simp [d])))
    (separate_of_avoid rt cr ht hy hz zy (fun _ h _ j r => g _ h _ j r _ (by simp [d])))
    (fun p hp => ⟨full _ (sub hp) _ hx,full _ (sub hp) _ hy,full _ (sub hp) _ hz⟩)

end Brass
