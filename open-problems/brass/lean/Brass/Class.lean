import Brass.Frame

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Close (s : Finset E) := ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ < 1

def Across (s t : Finset E) := ∀ x ∈ s, ∀ y ∈ t, ‖x-y‖ = 1

omit [NormedSpace ℝ E] in
theorem Across.rev {s t : Finset E} (h : Across s t) : Across t s := by
  intro y hy x hx
  rw [norm_sub_rev]
  exact h _ hx _ hy

structure Seed (s : Finset E) (A : Rail E) : Prop where
  mem : A.o ∈ s
  rep : ∃ t : Finset E, 2 < #t ∧ t ⊆ s ∧ A.InSet t

variable {s t : Finset E} {A B C D : Rail E} {x x' y y' : E}

theorem Rail.InSet.seed (h : A.InSet s) (hm : A.o ∈ s) (hs : 2 < #s) : Seed s A :=
  ⟨hm,s,hs,Subset.rfl,h⟩

theorem Seed.hit (h : Seed s A) (hs : ∀ p ∈ s, ‖x-p‖=1) : A.Hits x := by
  obtain ⟨r,hr,sub,u⟩ := h.rep
  exact u.hits hr (fun p hp => hs p (sub hp))

theorem Seed.duo (a : Seed s A) (b : Seed t B) (ab : Across s t) (e : A.u=B.u) : Duo A B :=
  ⟨e,a.hit (ab.rev _ b.mem)⟩

omit [NormedSpace ℝ E] in
theorem Across.rect (h : Across s t) (hs : Close s) (ht : Close t)
    (hx : x ∈ s) (hx' : x' ∈ s) (hy : y ∈ t) (hy' : y' ∈ t) : Rect x x' y y' :=
 ⟨hs _ hx _ hx',ht _ hy _ hy',h _ hx _ hy,h _ hx _ hy',h _ hx' _ hy,h _ hx' _ hy'⟩

theorem Across.planar (dim : finrank ℝ E = 3)
    (h : Across s t) (hs : Close s) (ht : Close t)
    (ns : 2 < #s) (nt : 2 < #t)
    {f : Form E} (nz : f ≠ 0) {a : ℝ} (fs : ∀ z ∈ s, f z = a) (ft : ∀ z ∈ t, f z = a) :
    ∃ C D, Seed s C ∧ Seed t D ∧ Duo C D ∧
      f C.u = 0 ∧ f C.o = a ∧ f D.o = a := by
  obtain ⟨x,hx,x',hx',ne⟩ := one_lt_card.mp (show 1 < #s by omega)
  obtain ⟨y,hy,y',hy',ne'⟩ := one_lt_card.mp (show 1 < #t by omega)
  let C := through x x' ne.symm
  let D : Rail E := ⟨y,C.u,C.unit⟩
  have g : ∀ z ∈ t, Along (x'-x) (z-y) := by
    intro z hz
    exact (h.rect hs ht hx hx' hy hz).samePlane dim nz
      (by rw [fs _ hx',fs _ hx]) (by rw [ft _ hy,fs _ hx]) (by rw [ft _ hz,fs _ hx]) ne
  have b : Along C.u (x'-x) := Rail.on_through ne.symm
  have i : C.InSet s := by
    intro z hz
    have e := (h.rev.rect ht hs hy hy' hx hz).samePlane dim nz
      (by rw [ft _ hy',ft _ hy]) (by rw [fs _ hx,ft _ hy]) (by rw [fs _ hz,ft _ hy]) ne'
    exact b.trans ((g _ hy').trans e)
  have j : D.InSet t := fun z hz => b.trans (g z hz)
  have k := i.seed hx ns
  have l := j.seed hy nt
  refine ⟨C,D,k,l,k.duo l h rfl,?_,fs _ hx,ft _ hy⟩
  change f (normalize (x'-x)) = 0
  simp [normalize,fs _ hx',fs _ hx]

end Brass
