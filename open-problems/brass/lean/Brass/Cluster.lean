import Brass.Peel
import Brass.Blocks

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def quant (z : ℝ) : ℕ := ⌊4 * (z+4)⌋₊

theorem quant_range {x : ℝ} (h : |x| ≤ 4) : quant x ∈ range 40 := by
  have t := abs_le.mp h
  have g : (quant x : ℝ) ≤ 4 * (x+4) := Nat.floor_le (by linarith)
  rw [mem_range]
  have e : (quant x : ℝ) < 40 := by linarith [t.2]
  exact_mod_cast e

theorem quant_near {x y : ℝ} (hx : |x| ≤ 4) (hy : |y| ≤ 4)
    (e : quant x = quant y) : |x-y| ≤ 1/4 := by
  have a : (quant x : ℝ) ≤ 4*(x+4) := Nat.floor_le (by linarith [(abs_le.mp hx).1])
  have b : 4*(x+4) < (quant x : ℝ)+1 := Nat.lt_floor_add_one _
  have c : (quant y : ℝ) ≤ 4*(y+4) := Nat.floor_le (by linarith [(abs_le.mp hy).1])
  have d : 4*(y+4) < (quant y : ℝ)+1 := Nat.lt_floor_add_one _
  rw [e] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem trim (s : Finset E) (f : E → ℝ) (h : ∀ x ∈ s, |f x| ≤ 4) :
    ∃ t ⊆ s, #s ≤ 40 * #t ∧ ∀ x ∈ t, ∀ y ∈ t, |f x-f y| ≤ 1/4 := by
  let g := fun k => s.filter (fun x => quant (f x)=k)
  obtain ⟨k,_,peak⟩ := (range 40).exists_max_image (fun k => #(g k)) (by simp)
  have sub : s ⊆ (range 40).biUnion g := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,quant_range (h _ hx),mem_filter.mpr ⟨hx,rfl⟩⟩
  have b := card_biUnion_le_card_mul (range 40) g #(g k) peak
  rw [card_range] at b
  refine ⟨g k,filter_subset _ _,(card_le_card sub).trans b,?_⟩
  intro x hx y hy
  obtain ⟨u,i⟩ := mem_filter.mp hx
  obtain ⟨v,j⟩ := mem_filter.mp hy
  exact quant_near (h _ u) (h _ v) (i.trans j.symm)

def boxCost (m : ℕ) := 40 * (40 * (40*m))

theorem cluster {s : Finset E} {z : E} (dim : finrank ℝ E = 3)
    {m : ℕ} (size : boxCost m ≤ #s) (pos : 0 < m)
    (short : ∀ x ∈ s, ‖x-z‖ ≤ 1) : ∃ t ⊆ s, #t=m ∧ Close t := by
  unfold boxCost at size
  have ne : s.Nonempty := card_pos.mp (by omega)
  let p x := x-z
  obtain ⟨P⟩ := peel_of p ne
  obtain ⟨Q⟩ := peel_of P.left ne
  obtain ⟨R⟩ := peel_of Q.left ne
  obtain ⟨A,sa,ca,g⟩ := trim s P.val (fun x hx =>
    (P.short.abs_le _).trans ((short _ hx).trans (by norm_num)))
  obtain ⟨B,sb,cb,k⟩ := trim A Q.val (by
    intro x hx
    have e : ‖p x‖ ≤ 1 := short _ (sa hx)
    exact (Q.short.abs_le _).trans ((P.residual x).trans (by linarith)))
  obtain ⟨C,sc,cc,l⟩ := trim B R.val (by
    intro x hx
    have e : ‖p x‖ ≤ 1 := short _ (sa (sb hx))
    exact (R.short.abs_le _).trans ((Q.residual x).trans (by linarith [P.residual x])))
  obtain ⟨t,st,ct⟩ := exists_subset_card_eq (show m ≤ #C by omega)
  have ts := st.trans (sc.trans (sb.trans sa))
  refine ⟨t,ts,ct,?_⟩
  intro x hx y hy
  have a := g _ (sb (sc (st hx))) _ (sb (sc (st hy)))
  have b := k _ (sc (st hx)) _ (sc (st hy))
  have c := l _ (st hx) _ (st hy)
  have r := R.cost x y
  rw [P.all Q R dim x (ts hx),P.all Q R dim y (ts hy),sub_self,norm_zero] at r
  have d : ‖p x - p y‖ < 1 := by linarith [P.cost x y,Q.cost x y]
  simpa [p] using d

theorem Blocks.shrink {s : Finset E} {p : Parts E} {m : ℕ}
    (b : Blocks s (boxCost m) p) (dim : finrank ℝ E = 3) (pos : 0 < m) :
    ∃ q, Batch s m q := by
  have cut : ∀ i, ∃ t ⊆ p i, #t=m ∧ Close t := by
    intro i
    obtain ⟨j,ne⟩ := exists_ne i
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(p j) by
      rw [b.size,boxCost]
      positivity)
    exact cluster dim (b.size _).ge pos (fun _ hx => (b.edge _ _ ne.symm _ hx _ hz).le)
  choose q sub size close using cut
  exact ⟨q,⟨⟨fun i => (sub i).trans (b.sub _),size,
    fun i j ne _ u _ v => b.edge _ _ ne _ (sub i u) _ (sub j v)⟩,close⟩⟩

theorem MinDegree.seed {s : Finset E} (h : MinDegree s) (dim : finrank ℝ E = 3)
    (ext : NoStrict E) (large : crest (boxCost amount) ≤ #s) :
    ∃ L q, Core s amount L q := by
  have pos : 0 < amount := by decide
  obtain ⟨p,hp⟩ := h.blocks (by unfold boxCost; positivity) large
  obtain ⟨_,g⟩ := hp.shrink dim pos
  exact g.forced dim ext

end Brass
