module

public import Nilsson.AffineBlocks
public import Mathlib.Data.Fintype.Sum

/-!
Combinatorics of basis slots. The support of an injective word
records the occupied rows and the complementary parameter slots.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I : Type*} {s : ℕ}

abbrev Letters (I : Type*) (s : ℕ) := I ⊕ Fin s
abbrev Layout (I : Type*) (s : ℕ) := Fin (s+1) → Letters I s

def slots : Matching I (Fin s) → Fin s → Letters I s
  | [] => Sum.inr
  | (j,t)::l => Function.update (slots l) t (.inl j)

def layout (i : I) (l : Matching I (Fin s)) : Layout I s := Fin.cons (.inl i) (slots l)

def Block.layout (b : Block I (Fin s)) := Edge.layout b.head b.pairs

theorem slots_inr (l : Matching I (Fin s)) (u t : Fin s) :
    slots l u = .inr t ↔ u = t ∧ t ∉ l.map Prod.snd := by
  induction l with
  | nil => simp [slots]
  | cons p l ih =>
    rcases p with ⟨j,r⟩
    by_cases h : u = r
    · simp [slots,h]; aesop
    rw [slots,Function.update_of_ne h,ih]
    simp
    aesop

theorem slots_inl (l : Matching I (Fin s)) (hl : (l.map Prod.snd).Nodup) (j : I) :
    Sum.inl j ∈ Set.range (slots l) ↔ j ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [slots]
  | cons p l ih =>
    rcases p with ⟨k,t⟩
    obtain ⟨ht,hl'⟩ := List.nodup_cons.mp hl
    have e := (slots_inr l t t).mpr ⟨rfl,ht⟩
    rw [List.map_cons,List.mem_cons,← ih hl']
    constructor
    · rintro ⟨u,hu⟩
      by_cases h : u = t
      · subst u; left; simpa [slots] using hu.symm
      right
      exact ⟨u,by rwa [slots,Function.update_of_ne h] at hu⟩
    rintro (rfl|⟨u,hu⟩)
    · exact ⟨t,by simp [slots]⟩
    have h : u ≠ t := by rintro rfl; rw [e] at hu; contradiction
    exact ⟨u,by rw [slots,Function.update_of_ne h,hu]⟩

theorem slots_inj (l : Matching I (Fin s)) (hr : (l.map Prod.fst).Nodup)
    (hc : (l.map Prod.snd).Nodup) : Function.Injective (slots l) := by
  induction l with
  | nil => exact Sum.inr_injective
  | cons p l ih =>
    rcases p with ⟨k,t⟩
    obtain ⟨hk,hr'⟩ := List.nodup_cons.mp hr
    have hc' := (List.nodup_cons.mp hc).2
    have h : Sum.inl k ∉ Set.range (slots l) := mt (slots_inl l hc' k).mp hk
    intro u v e
    by_cases hu : u = t
    · subst u
      by_cases hv : v = t
      · exact hv.symm
      rw [slots,Function.update_self,Function.update_of_ne hv] at e
      exact (h ⟨v,e.symm⟩).elim
    by_cases hv : v = t
    · subst v
      rw [slots,Function.update_self,Function.update_of_ne hu] at e
      exact (h ⟨u,e⟩).elim
    rw [slots,Function.update_of_ne hu,Function.update_of_ne hv] at e
    exact ih hr' hc' e

theorem Block.layout_inj (b : Block I (Fin s)) : Function.Injective b.layout := by
  have hh : Sum.inl b.head ∉ Set.range (slots b.pairs) :=
    mt (slots_inl _ b.cols _).mp (List.nodup_cons.mp b.rows).1
  have he := slots_inj _ (List.nodup_cons.mp b.rows).2 b.cols
  intro u v
  refine Fin.cases ?_ (fun i => ?_) u
  · refine Fin.cases (by simp) (fun j e => ?_) v
    exact (hh ⟨j,e.symm⟩).elim
  refine Fin.cases (fun e => (hh ⟨i,e⟩).elim) (fun j e => ?_) v
  exact congrArg Fin.succ (he e)

theorem Block.layout_inl (b : Block I (Fin s)) (i : I) :
    Sum.inl i ∈ Set.range b.layout ↔ i ∈ b.head :: b.pairs.map Prod.fst := by
  rw [List.mem_cons,← slots_inl _ b.cols]
  constructor
  · rintro ⟨u,h⟩
    revert h
    exact Fin.cases (fun h => Or.inl (Sum.inl.inj h.symm)) (fun j e => Or.inr ⟨j,e⟩) u
  rintro (rfl | ⟨j,h⟩)
  · exact ⟨0,rfl⟩
  exact ⟨j.succ,h⟩

theorem Block.layout_inr (b : Block I (Fin s)) (t : Fin s) :
    Sum.inr t ∈ Set.range b.layout ↔ t ∉ b.pairs.map Prod.snd := by
  constructor
  · rintro ⟨u,h⟩
    revert h
    refine Fin.cases ?_ (fun j e => ((slots_inr _ _ _).mp e).2) u
    simp [Block.layout,Edge.layout]
  intro ht
  exact ⟨t.succ,(slots_inr _ _ _).mpr ⟨rfl,ht⟩⟩

theorem matches_iff (b d : Block I (Fin s)) :
    Matches b d ↔ Set.range b.layout = Set.range d.layout := by
  rw [Matches,List.perm_ext_iff_of_nodup b.rows d.rows,
    List.perm_ext_iff_of_nodup b.cols d.cols]
  constructor
  · rintro ⟨hr,hc⟩
    ext x
    rcases x with i|t
    · exact (b.layout_inl i).trans ((hr _).trans (d.layout_inl i).symm)
    exact (b.layout_inr t).trans ((not_congr (hc _)).trans (d.layout_inr t).symm)
  intro h
  exact ⟨fun i => by rw [← b.layout_inl,h,d.layout_inl],
    fun t => not_iff_not.mp (by rw [← b.layout_inr,h,d.layout_inr])⟩

theorem block_cover [Fintype I] (w : Layout I s) (hw : Function.Injective w) :
    ∃ b : Block I (Fin s), Set.range b.layout = Set.range w := by
  classical
  let R := Finset.univ.filter fun i : I => Sum.inl i ∈ Set.range w
  let T := Finset.univ.filter fun t : Fin s => Sum.inr t ∈ Set.range w
  let U := Finset.univ.filter fun t : Fin s => Sum.inr t ∉ Set.range w
  have hc : R.card + T.card = s+1 := by
    have he : R.disjSum T = Finset.univ.image w := by
      ext x
      cases x <;> simp [R,T,Finset.mem_disjSum,Set.mem_range]
    rw [← Finset.card_disjSum,he,Finset.card_image_of_injective _ hw,Finset.card_univ,
      Fintype.card_fin]
  have hu : T.card + U.card = s := by
    rw [show T.card + U.card = Finset.univ.card from
      Finset.card_filter_add_card_filter_not (fun t : Fin s => Sum.inr t ∈ Set.range w)]
    simp
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  let l := (R.erase i).toList.zip U.toList
  have hl : (R.erase i).toList.length = U.toList.length := by
    rw [Finset.length_toList,Finset.length_toList,Finset.card_erase_of_mem hi]
    omega
  have h1 : l.map Prod.fst = (R.erase i).toList := List.map_fst_zip hl.le
  have h2 : l.map Prod.snd = U.toList := List.map_snd_zip hl.ge
  let b : Block I (Fin s) := ⟨i,l,by rw [h1]; simp [Finset.nodup_toList],by rw [h2]; exact Finset.nodup_toList _⟩
  refine ⟨b,?_⟩
  ext x
  rcases x with j|t
  · rw [b.layout_inl]
    change j ∈ i :: l.map Prod.fst ↔ _
    rw [h1,List.mem_cons,Finset.mem_toList,Finset.mem_erase]
    have hj : j ∈ R ↔ Sum.inl j ∈ Set.range w := by simp [R]
    rw [← hj]
    by_cases h : j = i
    · simp [h,hi]
    simp [h]
  rw [b.layout_inr]
  change t ∉ l.map Prod.snd ↔ _
  rw [h2]
  simp [U]

theorem layout_sort [Fintype I] (w : Layout I s) (hw : Function.Injective w) :
    ∃ (b : Block I (Fin s)) (σ : Equiv.Perm (Fin (s+1))), w = b.layout ∘ σ := by
  obtain ⟨b,hb⟩ := block_cover w hw
  have he : ∀ i, ∃ j, b.layout j = w i := fun i =>
    (show w i ∈ Set.range b.layout by rw [hb]; exact Set.mem_range_self i)
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j h
    apply hw
    rw [← hf i,← hf j,h]
  exact ⟨b,Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,
    funext fun i => (hf i).symm⟩

end Nilsson.Affine.Edge
