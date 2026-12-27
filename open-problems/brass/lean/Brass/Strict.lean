import Brass.Peak

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Filter

def total (p : Parts E) := univ.biUnion p
def eight (F : Pairs E) : Eight E := fun i b => (F i).atBit b

variable {s : Finset E} {p : Parts E} {F : Pairs E} {m : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_total {i : Idx} {x : E} (hx : x ∈ p i) : x ∈ total p :=
  mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

omit [NormedSpace ℝ E] in
theorem Batch.squash (h : Batch s m p) : Batch (total p) m p where
  sub _ _ := mem_total
  size := h.size
  edge := h.edge
  close := h.close

omit [NormedSpace ℝ E] in
theorem Batch.diam (h : Batch s m p) {x y : E} (hx : x ∈ total p) (hy : y ∈ total p) :
    ‖x-y‖ ≤ 1 := by
  obtain ⟨i,_,a⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,b⟩ := mem_biUnion.mp hy
  rcases eq_or_ne i j with rfl|e
  · exact (h.close _ _ a _ b).le
  · exact (h.edge _ _ e _ a _ b).le

theorem Stage.bit (d : Stage s p F ∅) (i : Idx) (b : Bool) : eight F i b ∈ p i :=
  (d.inside i (by simp)).bit b

theorem Batch.peak (h : Batch s m p) (d : Stage (total p) p F ∅)
    {i j : Idx} {b c : Bool} {f g : Form E} (short : Short f)
    (top : f (eight F i b) - f (eight F j c) = 1)
    (own : ∀ a, b ≠ a → g (eight F i a) < g (eight F i b)) :
    ∀ᶠ (r : ℝ) in atTop, Peak (eight F) i b (r • f + g) := by
  have maxf : ∀ z ∈ total p, f z ≤ f (eight F i b) := by
    intro z hz
    have q := (short _).trans (h.diam hz (mem_total (d.bit j c)))
    rw [map_sub] at q
    linarith
  refine eventualPeak (fun k a => maxf _ (mem_total (d.bit k a))) ?_ own
  intro k a ne
  refine (maxf _ (mem_total (d.bit k a))).lt_of_ne ?_
  intro e
  have ap := d.ready i (by simp) k (by simp) ne
  exact ap.noFace _ _ ((F i).bit_end b) ((F k).bit_end a)
    ⟨f,by intro ef; simp [ef] at top,e.symm,maxf⟩

theorem Batch.strict (h : Batch s m p) (d : Stage (total p) p F ∅)
    (dim : finrank ℝ E = 3) {i j : Idx} (ne : i ≠ j) (b c : Bool) :
    ∃ f : Form E, Peak (eight F) i b f ∧ Peak (eight F) j c (-f) := by
  obtain ⟨f,hf,q⟩ := norming (eight F i b - eight F j c)
  rw [h.edge i j ne _ (d.bit i b) _ (d.bit j c),map_sub] at q
  have u := d.inside i (by simp)
  have v := d.inside j (by simp)
  have rect := (h.edge i j ne).rect (h.close i) (h.close j) u.1 u.2 v.1 v.2
  have ap := d.ready i (by simp) j (by simp) ne
  obtain ⟨φ,ψ,_,φi,φj,_,ψi,ψj,_⟩ := (rect.tri (F i).ne ap.independence).forms dim
  let g := aim b φ - aim c ψ
  have first : ∀ a, b ≠ a → g (eight F i a) < g (eight F i b) := by
    intro a na
    simp only [g,eight,LinearMap.sub_apply]
    rw [aim_flat (a:=F i) ψi c a b]
    exact sub_lt_sub_right (aim_hit φi b a na) _
  have last : ∀ a, c ≠ a → (-g) (eight F j a) < (-g) (eight F j c) := by
    intro a na
    simp only [g,eight,neg_sub,LinearMap.sub_apply]
    rw [aim_flat (a:=F j) φj b a c]
    exact sub_lt_sub_right (aim_hit ψj c a na) _
  have reverse : (-f) (eight F j c) - (-f) (eight F i b) = 1 := by
    simpa [sub_eq_add_neg,add_comm] using q
  obtain ⟨r,r1,r2⟩ := ((h.peak d hf q first).and (h.peak d hf.neg reverse last)).exists
  exact ⟨_,r1,by simpa only [smul_neg,neg_add] using r2⟩

theorem Batch.forced (h : Batch s amount p) (dim : finrank ℝ E = 3)
    (ext : NoStrict E) : ∃ L q, Core s amount L q := by
  apply h.core_of_paired dim _ (by decide)
  by_contra np
  obtain ⟨F,d⟩ := h.squash.extract dim np
  refine ext ⟨eight F,?_,fun _ _ ne => h.strict d dim ne⟩
  intro i b j c eq
  rcases eq_or_ne i j with rfl|ne
  · exact ⟨rfl,(F i).inj eq⟩
  have e := h.edge i j ne _ (d.bit i b) _ (d.bit j c)
  simp [eq] at e

end Brass
