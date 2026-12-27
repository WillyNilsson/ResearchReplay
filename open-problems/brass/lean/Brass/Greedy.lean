import Brass.Duet

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def avoid (V t : Finset E) (x : E) := t.filter (fun y => ¬Face V x y)

def fail (V s t : Finset E) := s.filter (fun x => 64 * #(avoid V t x) < #t)

variable {s t V : Finset E} {x y : E}

theorem few_fail (dim : finrank ℝ E = 3) (st : Across s t) (hs : Close s)
    (ht : Close t) (a : s ⊆ V) (b : t ⊆ V) (cs : Cap s) (ct : Cap t) (nt : 64 ≤ #t) :
    #(fail V s t) ≤ 31 := by
  by_contra! contra
  obtain ⟨r,rr,c⟩ := exists_subset_card_eq (show 32 ≤ #(fail V s t) by omega)
  have rs : r ⊆ s := rr.trans (filter_subset _ _)
  let d := r.biUnion (avoid V t)
  have few : #d ≤ #r * (#t / 64) := by
    apply card_biUnion_le_card_mul
    intro x hx
    have e := (mem_filter.mp (rr hx)).2
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr (by omega)
  have count : 32 ≤ #(t \ d) := by
    have e := card_le_card_sdiff_add_card (s:=t) (t:=d)
    rw [c] at few
    omega
  have dt : t \ d ⊆ t := sdiff_subset
  have edge : Across r (t\d) := fun _ h _ j => st _ (rs h) _ (dt j)
  refine edge.cap_faces dim (fun _ h _ j => hs _ (rs h) _ (rs j))
    (fun _ h _ j => ht _ (dt h) _ (dt j)) (rs.trans a) (dt.trans b)
    (cs.sub rs) (ct.sub dt) c.ge count ?_
  intro x hx y hy
  by_contra nf
  exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨dt hy,nf⟩⟩)

theorem atMostFour (r : Finset Idx) : #r ≤ 4 := by
  simpa [Idx] using card_le_univ r

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cover4 (r : Finset Idx) (f : Idx → Finset E) (b : ℕ)
    (n : ∀ i ∈ r, #(f i) ≤ b) : #(r.biUnion f) ≤ 4 * b :=
  (card_biUnion_le_card_mul r f b n).trans (Nat.mul_le_mul_right _ (atMostFour _))

variable {m : ℕ} {p : Parts E} {u : Finset Idx} {i : Idx}

theorem Batch.pick (h : Batch s m p) (dim : finrank ℝ E = 3) (ni : i ∉ u)
    (cap : Cap (p i)) (r : Parts E)
    (valid : ∀ j ∈ u, r j ⊆ p j ∧ Cap (p j) ∧ 64 ≤ #(r j))
    {c : Finset E} (sub : c ⊆ p i) (enough : 124 < #c) :
    ∃ x ∈ c, ∀ j ∈ u, #(r j) ≤ 64 * #(avoid s (r j) x) := by
  let f := fun j => fail s (p i) (r j)
  have count : #(u.biUnion f) ≤ 4 * 31 := by
    refine cover4 _ _ _ ?_
    intro j hj
    obtain ⟨subj,cj,nj⟩ := valid j hj
    have e := h.edge i j (fun eq => ni (eq ▸ hj))
    exact few_fail dim (fun _ a _ b => e _ a _ (subj b)) (h.close i)
      (fun _ a _ b => h.close _ _ (subj a) _ (subj b))
      (h.sub i) (subj.trans (h.sub _)) cap (cj.sub subj) nj
  have many := card_le_card_sdiff_add_card (s:=c) (t:=u.biUnion f)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(c \ u.biUnion f) by omega)
  obtain ⟨xc,fresh⟩ := mem_sdiff.mp hx
  refine ⟨x,xc,?_⟩
  intro j hj
  by_contra! bad
  exact fresh (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨sub xc,bad⟩⟩)

theorem clear_tubes (c : Finset E) (cap : Cap c) (x : E) (F : Idx → Duet E) :
    ∃ t ⊆ c, #c ≤ #t+12 ∧ ∀ y ∈ t, x ≠ y ∧ ∀ j, ¬ Along (F j).dir (y-x) := by
  let f := fun j => tube c x (F j).dir
  let d := univ.biUnion f
  have b : #d ≤ 4*3 := cover4 _ _ _ (fun j _ => cap _ _)
  have e := card_le_card_sdiff_add_card (s:=c) (t:=d)
  refine ⟨c \ d,sdiff_subset,by omega,?_⟩
  intro y hy
  obtain ⟨yc,ny⟩ := mem_sdiff.mp hy
  have ne : ∀ j, ¬ Along (F j).dir (y-x) :=
    fun j a => ny (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨yc,a⟩⟩)
  exact ⟨fun eq => ne 0 (by rw [eq]; simp),ne⟩

end Brass
