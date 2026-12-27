import Brass.Cap

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Long (s : Finset E) where
  L : Rail E
  t : Finset E
  orig : L.o ∈ s
  sub : t ⊆ s
  on : L.InSet t
  many : 3 < #t

def Mark (s : Finset E) (x : E) := ∃ l : Long s, l.L.Inner l.t x

variable {s t V : Finset E} {x y : E}

theorem long_of (h : ¬ Cap s) : Nonempty (Long s) := by
  unfold Cap at h
  push Not at h
  obtain ⟨p,u,g⟩ := h
  let t := tube s p u
  change 3 < #t at g
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < #t by omega)
  have he : ∀ z ∈ t, Along u (z-x) := by
    intro z hz
    have e := (mem_filter.mp hz).2.sub (mem_filter.mp hx).2
    rwa [show z-p-(x-p)=z-x by abel] at e
  have inv := (he y hy).symm (sub_ne_zero.mpr ne.symm)
  exact ⟨⟨through x y ne.symm,t,(mem_filter.mp hx).1,filter_subset _ _,
    fun z hz => (Rail.through_iff ne.symm).mpr (inv.trans (he z hz)),g⟩⟩

theorem Long.seed (a : Long s) : Seed s a.L :=
  ⟨a.orig,a.t,lt_trans (by decide) a.many,a.sub,a.on⟩

theorem Seed.redirect {A : Rail E} {u : E} (h : Seed s A)
    (hu : ‖u‖=1) (e : Along u A.u) : Seed s (⟨A.o,u,hu⟩ : Rail E) := by
  obtain ⟨r,n,sub,on⟩ := h.rep
  exact ⟨h.mem,r,n,sub,fun x hx => e.trans (on x hx)⟩

theorem Mark.mem (h : Mark s x) : x ∈ s := by
  obtain ⟨l,i⟩ := h
  exact l.sub i.1

theorem Long.two (a : Long s) : ∃ x y, x ≠ y ∧
    a.L.Inner a.t x ∧ a.L.Inner a.t y := by
  have c := a.many
  obtain ⟨u,n,h⟩ := a.on.inner (card_pos.mp (by omega))
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < #u by omega)
  exact ⟨x,y,ne,h x hx,h y hy⟩

theorem Long.whole (l : Long s) (sub : s ⊆ V) (m : l.L.Inner l.t x) (h : Face V x y) :
    ∀ z ∈ l.t, Face V z y := by
  obtain ⟨f,nf,e,mx⟩ := h
  have u := m.kill l.on (f:=f) (fun _ hz => mx _ (sub (l.sub hz)))
  intro z hz
  have v := ((l.on z hz).const u).trans ((l.on _ m.1).const u).symm
  exact ⟨f,nf,v.trans e,fun _ hp => (mx _ hp).trans_eq v.symm⟩

theorem Long.few (dim : finrank ℝ E = 3) (l : Long s) (sub : s ⊆ V) (sub' : t ⊆ V)
    (st : Across s t) (hs : Close s) (ht : Close t) (ct : Cap t)
    (m : l.L.Inner l.t x) :
    #(t.filter (Face V x)) < 32 := by
  by_contra! big
  obtain ⟨r,rr,c,g⟩ := (ct.sub (filter_subset _ _)).avoid big 4 le_rfl
    (d:={l.L.u}) (by simp)
  have rt : r ⊆ t := rr.trans (filter_subset _ _)
  obtain ⟨u,hu,v,hv,w,hw,ne,nw⟩ := (ct.sub rt).triangle (by omega)
  have cr : Across l.t r := fun _ h _ j => st _ (l.sub h) _ (rt j)
  have c1 : Close l.t := fun _ h _ j => hs _ (l.sub h) _ (l.sub j)
  have c2 : Close r := fun _ h _ j => ht _ (rt h) _ (rt j)
  have avoid : ∀ a ∈ r, ∀ b ∈ r, a ≠ b → Separate l.t a b := by
    intro a ha b hb ab
    apply separate_of_avoid cr c1 c2 ha hb ab
    intro z hz z' hz' zz al
    exact g _ ha _ hb ab _ (mem_singleton_self _)
      (((l.on z' hz').along (l.on z hz)).trans (al.symm (sub_ne_zero.mpr zz.symm)))
  have full : ∀ p ∈ r, ∀ a ∈ l.t, Face V a p :=
    fun p hp => l.whole sub m (mem_filter.mp (rr hp)).2
  exact no_panel V (l.sub.trans sub) l.many dim (sub' (rt hu)) (sub' (rt hv)) (sub' (rt hw))
    ne nw (avoid _ hu _ hv ne.symm)
    (avoid _ hu _ hw (by intro e; exact nw (by simp [e])))
    (avoid _ hv _ hw (by intro e; exact nw (by simp [e])))
    (fun p hp => ⟨full _ hu p hp,full _ hv p hp,full _ hw p hp⟩)

end Brass
