import Brass.Greedy

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Pairs (E : Type*) := Idx → Duet E

def pool (s : Finset E) (p : Parts E) (F : Pairs E) (U : Finset Idx) (i : Idx) :=
  (p i).filter (fun x => ∀ j ∉ U, (F j).Outside s x)

def reserve (n : ℕ) := 256 * 4096^n

theorem reserve_ge (n : ℕ) : 256 ≤ reserve n := by
  have t : 0 < (4096:ℕ)^n := by positivity
  unfold reserve
  omega

structure Stage (s : Finset E) (p : Parts E) (F : Pairs E) (U : Finset Idx) : Prop where
  inside : ∀ i ∉ U, (F i).In (p i)
  ready : ∀ i ∉ U, ∀ j ∉ U, i ≠ j → Duet.Apart s (F i) (F j)
  caps : ∀ i ∈ U, Cap (p i)
  large : ∀ i ∈ U, reserve #U ≤ #(pool s p F U i)

variable {s : Finset E} {m : ℕ} {p : Parts E} {F : Pairs E} {U : Finset Idx} {i : Idx}

theorem Stage.add (g : Stage s p F U) (_hi : i ∈ U)
    {x y : E} (hx : x ∈ pool s p F U i) (hy : y ∈ pool s p F U i) (ne : x ≠ y)
    (dirs : ∀ j, ¬ Along (F j).dir (y-x))
    (many : ∀ j ∈ U.erase i, reserve #(U.erase i) ≤ #(avoid s (avoid s (pool s p F U j) x) y)) :
    Stage s p (Function.update F i ⟨x,y,ne⟩) (U.erase i) := by
  have px := (mem_filter.mp hx).2
  have py := (mem_filter.mp hy).2
  have fresh : ∀ j ∉ U, Duet.Apart s (F j) ⟨x,y,ne⟩ := by
    intro j hj
    refine ⟨dirs _,?_⟩
    intro u v hu hv
    rcases hv with rfl|rfl
    · exact (px _ hj).notFace hu
    · exact (py _ hj).notFace hu
  have older : ∀ j ∉ U.erase i, j ≠ i → j ∉ U :=
    fun j hj n t => hj (mem_erase.mpr ⟨n,t⟩)
  constructor
  · intro j hj
    by_cases diff : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩
    · rw [Function.update_of_ne diff]
      exact g.inside _ (older j hj diff)
  · intro j hj k hk n
    by_cases diff : j = i
    · subst j
      rw [Function.update_self,Function.update_of_ne n.symm]
      exact (fresh k (older k hk n.symm)).rev
    rw [Function.update_of_ne diff]
    by_cases eq : k = i
    · subst k
      rw [Function.update_self]
      exact fresh j (older j hj diff)
    rw [Function.update_of_ne eq]
    exact g.ready _ (older j hj diff) _ (older k hk eq) n
  · intro j hj
    exact g.caps _ (mem_erase.mp hj).2
  · intro j hj
    refine (many j hj).trans (card_le_card ?_)
    intro z hz
    obtain ⟨r,yn⟩ := mem_filter.mp hz
    obtain ⟨k,xn⟩ := mem_filter.mp r
    obtain ⟨a,b⟩ := mem_filter.mp k
    refine mem_filter.mpr ⟨a,?_⟩
    intro l hl
    by_cases eq : l = i
    · subst l
      rw [Function.update_self]
      exact ⟨xn,yn⟩
    · rw [Function.update_of_ne eq]
      exact b _ (older l hl eq)

theorem Stage.step (g : Stage s p F U) (h : Batch s m p) (dim : finrank ℝ E = 3)
    (hi : i ∈ U) : ∃ t, Stage s p t (U.erase i) := by
  let r := pool s p F U
  have eq : reserve #U = 4096 * reserve #(U.erase i) := by
    have d : #U = #(U.erase i)+1 := (card_erase_add_one hi).symm
    unfold reserve
    conv => lhs; rw [d,pow_succ]
    ring
  have n := reserve_ge #(U.erase i)
  have size : ∀ j ∈ U, 4096 * reserve #(U.erase i) ≤ #(r j) :=
    fun j hj => eq ▸ g.large j hj
  have ns := size i hi
  have ok : ∀ j ∈ U.erase i, r j ⊆ p j ∧ Cap (p j) ∧ 64 ≤ #(r j) := by
    intro j hj
    have a := (mem_erase.mp hj).2
    exact ⟨filter_subset _ _,g.caps _ a,by have := size j a; omega⟩
  have cap := g.caps i hi
  have sub : r i ⊆ p i := filter_subset _ _
  obtain ⟨x,hx,sx⟩ := h.pick dim (notMem_erase i U) cap r ok sub (by omega)
  let r' := fun j => avoid s (r j) x
  have good : ∀ j ∈ U.erase i, r' j ⊆ p j ∧ Cap (p j) ∧ 64 ≤ #(r' j) := by
    intro j hj
    obtain ⟨a,b,_⟩ := ok j hj
    have l := sx j hj
    have e := size j (mem_erase.mp hj).2
    exact ⟨(filter_subset _ _).trans a,b,by unfold r'; omega⟩
  obtain ⟨t,subt,many,clear⟩ := clear_tubes (r i) (cap.sub sub) x F
  obtain ⟨y,hy,sy⟩ := h.pick dim (notMem_erase i U) cap r' good (subt.trans sub) (by omega)
  refine ⟨_,g.add hi hx (subt hy) (clear _ hy).1 (clear _ hy).2 ?_⟩
  intro j hj
  have e := size j (mem_erase.mp hj).2
  have l := sx j hj
  have k := sy j hj
  change #(avoid s (r j) x) ≤ 64 * #(avoid s (avoid s (r j) x) y) at k
  change reserve #(U.erase i) ≤ #(avoid s (avoid s (r j) x) y)
  omega

end Brass
