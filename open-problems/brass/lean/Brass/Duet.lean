import Brass.Mark

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Duet (E : Type*) where
  x : E
  y : E
  ne : x ≠ y

namespace Duet

variable {V s t : Finset E} {a b : Duet E} {z : E}

def atBit (a : Duet E) (i : Bool) := if i then a.y else a.x
def Ends (a : Duet E) (z : E) := z=a.x ∨ z=a.y
def In (a : Duet E) (s : Finset E) := a.x ∈ s ∧ a.y ∈ s
def dir (a : Duet E) := a.y - a.x

omit [NormedSpace ℝ E] in
theorem nz (a : Duet E) : a.dir ≠ 0 := sub_ne_zero.mpr a.ne.symm
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Ends.mem (h : a.Ends z) (g : a.In s) : z ∈ s := by rcases h with rfl|rfl; exact g.1; exact g.2
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem bit_end (a : Duet E) (i : Bool) : a.Ends (a.atBit i) := by cases i <;> simp [atBit,Ends]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem In.bit (h : a.In s) (i : Bool) : a.atBit i ∈ s := (a.bit_end i).mem h
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem inj (a : Duet E) : Function.Injective a.atBit := by
  intro i j he
  cases i <;> cases j <;> simp [atBit,a.ne,a.ne.symm] at *

def Outside (a : Duet E) (V : Finset E) (x : E) :=
  ¬ Face V a.x x ∧ ¬ Face V a.y x

theorem Outside.notFace (h : a.Outside V z) {w : E} (g : a.Ends w) : ¬ Face V w z := by
  rcases g with rfl|rfl
  · exact h.1
  · exact h.2

structure Apart (V : Finset E) (a b : Duet E) : Prop where
  independence : ¬ Along a.dir b.dir
  noFace : ∀ x y, a.Ends x → b.Ends y → ¬ Face V x y

theorem Apart.rev (h : Apart V a b) : Apart V b a where
  independence k := h.independence (k.symm a.nz)
  noFace x y hx hy g := h.noFace y x hy hx g.rev

def Marked (a : Duet E) (s : Finset E) :=
  ∃ l : Long s, l.L.Inner l.t a.x ∧ l.L.Inner l.t a.y

theorem Marked.two (h : a.Marked s) : a.In s := by
  obtain ⟨l,x,y⟩ := h
  exact ⟨l.sub x.1,l.sub y.1⟩

theorem Marked.seeds (h : a.Marked s) : ∃ L, Seed s L ∧ Along L.u a.dir := by
  obtain ⟨l,x,y⟩ := h
  exact ⟨l.L,l.seed,(l.on _ y.1).along (l.on _ x.1)⟩

theorem Marked.face (h : a.Marked s) (sub : s ⊆ V) {w : E}
    (hw : a.Ends w) (f : Face V w z) (x : E) (hx : a.Ends x) : Face V x z := by
  obtain ⟨l,p,q⟩ := h
  have g : l.L.Inner l.t w := by rcases hw with rfl|rfl; exact p; exact q
  exact l.whole sub g f x ((show a.In l.t from ⟨p.1,q.1⟩) |> hx.mem)

theorem Marked.sparse (h : a.Marked s) (dim : finrank ℝ E = 3)
    (sub : s ⊆ V) (sub' : t ⊆ V) (st : Across s t) (hs : Close s) (ht : Close t) (ct : Cap t) :
    #(t.filter (fun z => ¬a.Outside V z)) < 32 := by
  obtain ⟨l,x,y⟩ := h
  have e : t.filter (fun z => ¬a.Outside V z) ⊆ t.filter (Face V a.x) := by
    intro w hw
    obtain ⟨hw,n⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨hw,?_⟩
    by_contra nf
    exact n ⟨nf,fun f => nf (l.whole sub y f _ x.1)⟩
  exact (card_le_card e).trans_lt (l.few dim sub sub' st hs ht ct x)

theorem Marked.apart (h : a.Marked s) (g : b.Marked t)
    (dim : finrank ℝ E = 3) (sub : s ⊆ V) (sub' : t ⊆ V)
    (st : Across s t) (hs : Close s) (ht : Close t) (ne : ¬ Along a.dir b.dir) :
    Apart V a b := by
  refine ⟨ne,?_⟩
  intro x y hx hy e
  obtain ⟨f,nf,ef,mf⟩ := e
  obtain ⟨l,la,lb⟩ := h
  obtain ⟨r,ra,rb⟩ := g
  have xx : l.L.Inner l.t x := by rcases hx with rfl|rfl; exact la; exact lb
  have yy : r.L.Inner r.t y := by rcases hy with rfl|rfl; exact ra; exact rb
  have u := xx.kill l.on (f:=f) (fun _ hz => mf _ (sub (l.sub hz)))
  have v := yy.kill r.on (f:=f) (fun _ hz => (mf _ (sub' (r.sub hz))).trans_eq ef)
  have ex := ((l.on _ xx.1).const u).trans ((l.on _ la.1).const u).symm
  have ey := ((r.on _ yy.1).const v).trans ((r.on _ ra.1).const v).symm
  have e1 := ((l.on _ lb.1).const u).trans ((l.on _ la.1).const u).symm
  have e2 : f b.x = f a.x := by linarith
  have e3 := ((r.on _ rb.1).const v).trans ((r.on _ ra.1).const v).symm
  exact ne ((st.rect hs ht (l.sub la.1) (l.sub lb.1) (r.sub ra.1) (r.sub rb.1)).samePlane
    dim nf e1 e2 (e3.trans e2) a.ne)

end Duet

theorem Batch.marked {s : Finset E} {m : ℕ} {p : Parts E} (h : Batch s m p)
    (np : ¬Paired p) (dim : finrank ℝ E = 3)
    {i j : Idx} (ne : i ≠ j) {a b : Duet E}
    (ha : a.Marked (p i)) (hb : b.Marked (p j)) : Duet.Apart s a b := by
  apply ha.apart hb dim (h.sub i) (h.sub j) (h.edge i j ne) (h.close i) (h.close j)
  intro k
  obtain ⟨A,u,d⟩ := ha.seeds
  obtain ⟨B,v,e⟩ := hb.seeds
  exact np ⟨i,j,A,⟨B.o,A.u,A.unit⟩,ne,rfl,u,v.redirect A.unit ((d.trans k).trans (e.symm b.nz))⟩

end Brass
