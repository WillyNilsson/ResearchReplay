import Brass.Density
import Brass.Strict

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def edge (x y : E) := ‖x - y‖ = 1

omit [NormedSpace ℝ E] in
theorem edge.rev {x y : E} (h : edge x y) : edge y x := by
  unfold edge
  rw [norm_sub_rev]
  exact h

def nbr (s : Finset E) (x : E) := s.filter (edge x)
def deg (s : Finset E) (x : E) := #(nbr s x)
def MinDegree (s : Finset E) : Prop := ∀ x ∈ s, 749*#s ≤ 1000*deg s x

variable {s : Finset E}

def Pairs2 (s : Finset E) := (s ×ˢ s).filter (fun z => edge z.1 z.2)
def Triples (s : Finset E) := (s ×ˢ Pairs2 s).filter
  (fun z => edge z.1 z.2.1 ∧ edge z.1 z.2.2)
def Quads (s : Finset E) := (s ×ˢ Triples s).filter
  (fun z => edge z.1 z.2.1 ∧ edge z.1 z.2.2.1 ∧ edge z.1 z.2.2.2)

omit [NormedSpace ℝ E] in
theorem MinDegree.few (h : MinDegree s) {x : E} (hx : x ∈ s) :
    1000*#(s \ nbr s x) ≤ 251*#s := by
  have g : 749*#s ≤ 1000*#(nbr s x) := h _ hx
  rw [card_sdiff_of_subset (show nbr s x ⊆ s from filter_subset _ _)]
  omega

omit [NormedSpace ℝ E] in
theorem MinDegree.many (h : MinDegree s) {x y z : E}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    #s ≤ 5*#(s.filter (fun a => edge a x ∧ edge a y ∧ edge a z)) := by
  let d := s \ nbr s x ∪ (s \ nbr s y ∪ s \ nbr s z)
  have f : 1000*#d ≤ 753*#s := by
    have a := h.few hx
    have b := h.few hy
    have c := h.few hz
    unfold d
    have j := card_union_le (s \ nbr s x) (s \ nbr s y ∪ s \ nbr s z)
    have k := card_union_le (s \ nbr s y) (s \ nbr s z)
    omega
  have p := card_le_card_sdiff_add_card (s:=s) (t:=d)
  refine le_trans (b:=5*#(s \ d)) (by omega) (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro a ha
  obtain ⟨aS,out⟩ := mem_sdiff.mp ha
  have g : ∀ i, s \ nbr s i ⊆ d → edge a i := by
    intro i hi
    have e : a ∈ nbr s i := by
      by_contra ng
      exact out (hi (mem_sdiff.mpr ⟨aS,ng⟩))
    exact (mem_filter.mp e).2.rev
  refine mem_filter.mpr ⟨aS,g x subset_union_left,g y ?_,g z ?_⟩
  · exact subset_union_left.trans subset_union_right
  · exact subset_union_right.trans subset_union_right

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem add_extension {T : Type*} {V : Finset (E × T)} {y : T} {x : E}
    (hx : x ∈ s) (hv : (x,y) ∈ V) : x ∈ s.filter (fun z => (z,y) ∈ V) :=
  mem_filter.mpr ⟨hx,hv⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem many_extensions {T : Type*} {V : Finset (E × T)} {t : Finset T}
    (sub : V ⊆ s ×ˢ t) (h : ∀ y ∈ t, #s ≤ 5*#(s.filter (fun x => (x,y) ∈ V))) :
    #s * #t ≤ 5 * #V := by
  rw [full_count sub,mul_comm #s _,mul_sum]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

omit [NormedSpace ℝ E] in
theorem Pairs2.sub (s : Finset E) : Pairs2 s ⊆ s ×ˢ s := filter_subset _ _
omit [NormedSpace ℝ E] in
theorem Triples.sub (s : Finset E) : Triples s ⊆ s ×ˢ (s ×ˢ s) := by
  intro p hp
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mem_product.mpr ⟨a,Pairs2.sub _ b⟩
omit [NormedSpace ℝ E] in
theorem Quads.sub (s : Finset E) : Quads s ⊆ s ×ˢ (s ×ˢ (s ×ˢ s)) := by
  intro p hp
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mem_product.mpr ⟨a,Triples.sub _ b⟩

omit [NormedSpace ℝ E] in
theorem MinDegree.dense (h : MinDegree s) :
    #s * #(s ×ˢ (s ×ˢ s)) ≤ 125 * #(Quads s) := by
  have a : #s * #s ≤ 5 * #(Pairs2 s) := by
    refine many_extensions (Pairs2.sub _) ?_
    intro x hx
    refine (h.many hx hx hx).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_filter.mp hz).1,hx⟩,(mem_filter.mp hz).2.1⟩⟩
  have b : #s * #(Pairs2 s) ≤ 5 * #(Triples s) := by
    refine many_extensions (filter_subset _ _) ?_
    rintro ⟨x,y⟩ xy
    obtain ⟨hx,hy⟩ := mem_product.mp (Pairs2.sub s xy)
    refine (h.many hx hy hy).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro z hz
    obtain ⟨hs,e,f,_⟩ := mem_filter.mp hz
    exact add_extension hs (mem_filter.mpr ⟨mem_product.mpr ⟨hs,xy⟩,e,f⟩)
  have c : #s * #(Triples s) ≤ 5 * #(Quads s) := by
    refine many_extensions (filter_subset _ _) ?_
    rintro ⟨x,y,z⟩ xyz
    obtain ⟨hx,t⟩ := mem_product.mp (Triples.sub s xyz)
    obtain ⟨hy,hz⟩ := mem_product.mp t
    refine (h.many hx hy hz).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro w hw
    obtain ⟨hs,e⟩ := mem_filter.mp hw
    exact add_extension hs (mem_filter.mpr ⟨mem_product.mpr ⟨hs,xyz⟩,e⟩)
  simp only [card_product]
  linarith [Nat.mul_le_mul_left (#s * #s) a,Nat.mul_le_mul_left #s b]

end Brass
