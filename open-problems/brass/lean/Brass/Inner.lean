import Brass.Rail

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Rail
variable {L : Rail E} {s : Finset E} {x y : E}

def InSet (L : Rail E) (s : Finset E) := ∀ x ∈ s, L.On x

def Inner (L : Rail E) (s : Finset E) (x : E) :=
  x ∈ s ∧ (∃ p ∈ s, L.ix p < L.ix x) ∧ (∃ q ∈ s, L.ix x < L.ix q)

theorem InSet.inner (h : L.InSet s) (hn : s.Nonempty) :
    ∃ t : Finset E, #s ≤ #t + 2 ∧ ∀ x ∈ t, L.Inner s x := by
  obtain ⟨p,hp,lo⟩ := s.exists_min_image L.ix hn
  obtain ⟨q,hq,hi⟩ := s.exists_max_image L.ix hn
  refine ⟨(s.erase p).erase q,?_,?_⟩
  · have e := card_erase_of_mem hp
    have d := card_erase_le (s:=s.erase p) (a:=q)
    by_cases hq' : q ∈ s.erase p
    · rw [card_erase_of_mem hq']; omega
    · rw [erase_eq_of_notMem hq']; omega
  · intro x hx
    obtain ⟨xq,xp,xs⟩ := (show x ≠ q ∧ x ≠ p ∧ x ∈ s by simpa [mem_erase] using hx)
    exact ⟨xs,⟨p,hp,lt_of_le_of_ne (lo x xs) ((h p hp).ne_ix (h x xs) xp.symm)⟩,
      ⟨q,hq,lt_of_le_of_ne (hi x xs) ((h x xs).ne_ix (h q hq) xq)⟩⟩

theorem Inner.kill (h : L.Inner s x) (g : L.InSet s)
    {f : Form E} (mx : ∀ p ∈ s, f p ≤ f x) : f L.u = 0 := by
  obtain ⟨hx,⟨p,hp,lo⟩,⟨q,hq,hi⟩⟩ := h
  have t : ∀ y ∈ s, (L.ix y - L.ix x) * f L.u ≤ 0 := by
    intro y hy
    rw [← smul_eq_mul,← map_smul,← (g y hy).sub (g x hx),map_sub]
    exact sub_nonpos.mpr (mx y hy)
  rcases lt_trichotomy (f L.u) 0 with lt|eq|gt
  · exact ((t p hp).not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr lo) lt)).elim
  · exact eq
  · exact ((t q hq).not_gt (mul_pos (sub_pos.mpr hi) gt)).elim

theorem InSet.hits (g : L.InSet s) (hc : 2 < #s)
    (hy : ∀ x ∈ s, ‖y-x‖ = 1) : L.Hits y := by
  obtain ⟨t,ht,hi⟩ := g.inner (card_pos.mp (by omega))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #t by omega)
  have xs := (hi x hx).1
  apply hits_of (g x xs)
  constructor
  · intro f hf _
    exact (hf _).trans_eq (hy x xs)
  · obtain ⟨f,hf,he⟩ := norming (y-x)
    rw [hy x xs] at he
    refine ⟨f,hf,?_,he⟩
    have t : (-f) L.u = 0 := (hi x hx).kill g (by
      intro p hp
      have l := (hf _).trans_eq (hy p hp)
      rw [map_sub] at l he
      simp only [LinearMap.neg_apply]
      linarith)
    simpa using t

theorem InSet.two (_g : L.InSet s) (ge : 1 < #s) : ∃ x ∈ s, ∃ y ∈ s, x ≠ y :=
  one_lt_card.mp ge

theorem InSet.dichotomy (g : L.InSet s) (h : ∀ x ∈ s, ‖y-x‖ = 1) :
    #s ≤ 2 ∨ L.Hits y := by
  rcases le_or_gt #s 2 with le|gt
  · exact .inl le
  exact .inr (g.hits gt h)

end Rail
end Brass
