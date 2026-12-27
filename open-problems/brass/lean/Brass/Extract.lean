import Brass.Reserve

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def amount : ℕ := 10^18

theorem room (u : Finset Idx) : reserve #u + 124 ≤ amount := by
  have t := Nat.pow_le_pow_right (show 0 < 4096 by decide) (atMostFour u)
  unfold reserve amount
  norm_num at t ⊢
  omega

variable {s : Finset E} {p : Parts E} {F : Pairs E} {U : Finset Idx}

theorem duet_init (s : Finset E) (n : #s = amount) :
    ∃ a : Duet E, ¬Cap s → a.Marked s := by
  by_cases cap : Cap s
  · have t : 1 < #s := by rw [n]; decide
    obtain ⟨x,_,y,_,ne⟩ := one_lt_card.mp t
    exact ⟨⟨x,y,ne⟩,fun h => (h cap).elim⟩
  obtain ⟨l⟩ := long_of cap
  obtain ⟨x,y,ne,u,v⟩ := l.two
  exact ⟨⟨x,y,ne⟩,fun _ => ⟨l,u,v⟩⟩

theorem Batch.start (h : Batch s amount p) (dim : finrank ℝ E = 3)
    (np : ¬ Paired p) : ∃ F U, Stage s p F U := by
  choose F mark using (fun i => duet_init (p i) (h.size i))
  let U := univ.filter (fun i => Cap (p i))
  have done : ∀ i ∉ U, (F i).Marked (p i) :=
    fun i hi => mark i (fun c => hi (mem_filter.mpr ⟨mem_univ _,c⟩))
  refine ⟨F,U,⟨fun i hi => (done i hi).two,?_,fun i hi => (mem_filter.mp hi).2,?_⟩⟩
  · intro i hi j hj ne
    exact h.marked np dim ne (done i hi) (done j hj)
  intro i hi
  let f := fun j => (p i).filter (fun x => ¬(F j).Outside s x)
  let d := (univ\U).biUnion f
  have few : #d ≤ 4*31 := by
    refine cover4 _ _ _ ?_
    intro j hj
    have old := (mem_sdiff.mp hj).2
    have ne : j ≠ i := fun e => old (e.symm ▸ hi)
    exact Nat.le_of_lt_succ ((done j old).sparse dim (h.sub j) (h.sub i)
      (h.edge j i ne) (h.close j) (h.close i) (mem_filter.mp hi).2)
  have size := card_le_card_sdiff_add_card (s:=p i) (t:=d)
  rw [h.size] at size
  refine le_trans (b:=#(p i \ d)) (by have := room U; omega) (card_le_card ?_)
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  refine mem_filter.mpr ⟨a,?_⟩
  intro j hj
  by_contra nf
  exact b (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,mem_filter.mpr ⟨a,nf⟩⟩)

theorem Batch.extract (h : Batch s amount p) (dim : finrank ℝ E = 3)
    (np : ¬ Paired p) : ∃ F, Stage s p F ∅ := by
  obtain ⟨F,U,g⟩ := h.start dim np
  induction U using Finset.induction_on generalizing F with
  | empty => exact ⟨F,g⟩
  | @insert i t hi ih =>
    obtain ⟨f,u⟩ := g.step h dim (mem_insert_self i t)
    rw [erase_insert hi] at u
    exact ih f u

end Brass
