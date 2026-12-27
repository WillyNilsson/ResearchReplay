import Brass.Clique
import Brass.CommonSet

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def crest (m : ℕ) :=
  let d1 := clusterCost 125 m
  let d2 := clusterCost d1 m
  let d3 := clusterCost d2 m
  1 + 4*125*m + 4*d1*m + 4*d2*m + d3*m

theorem cost_pos {d : ℕ} (p : 0 < d) (m : ℕ) : 0 < clusterCost d m := by
  unfold clusterCost
  positivity

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem box_of_dense {s : Finset E} {V : Finset (E × E × E × E)} (m : ℕ)
    (sub : V ⊆ s ×ˢ (s ×ˢ (s ×ˢ s))) (large : crest m ≤ #s)
    (many : #s * #(s ×ˢ (s ×ˢ s)) ≤ 125*#V) :
    ∃ A ⊆ s, #A=m ∧ ∃ B ⊆ s, #B=m ∧ ∃ C ⊆ s, #C=m ∧ ∃ D ⊆ s, #D=m ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, (a,b,c,d) ∈ V := by
  let d1 := clusterCost 125 m
  let d2 := clusterCost d1 m
  let d3 := clusterCost d2 m
  change 1 + 4*125*m + 4*d1*m + 4*d2*m + d3*m ≤ #s at large
  obtain ⟨A,sa,ca,U,su,cu,j⟩ := one_block (m:=m) sub (by decide)
    (by omega) many
  rw [card_product] at cu
  change #s * #(s ×ˢ s) ≤ d1 * #U at cu
  have p1 : 0 < d1 := cost_pos (by decide) _
  obtain ⟨B,sb,cb,W,sw,cw,k⟩ := one_block (m:=m) su p1 (by omega) cu
  rw [card_product] at cw
  change #s * #s ≤ d2 * #W at cw
  have p2 : 0 < d2 := cost_pos p1 _
  obtain ⟨C,sc,cc,T,st,ct,l⟩ := one_block (m:=m) sw p2 (by omega) cw
  have p3 : 0 < d3 := cost_pos p2 _
  change #s ≤ d3 * #T at ct
  have enough : m ≤ #T := Nat.le_of_mul_le_mul_left (by omega : d3*m ≤ d3*#T) p3
  obtain ⟨D,sd,cd⟩ := exists_subset_card_eq enough
  exact ⟨A,sa,ca,B,sb,cb,C,sc,cc,D,sd.trans st,cd,
    fun a ha b hb c hc d hd => j _ ha _ (k _ hb _ (l _ hc _ (sd hd)))⟩

omit [NormedSpace ℝ E] in
theorem Quads.all {s : Finset E} {a b c d : E} (h : (a,b,c,d) ∈ Quads s) :
    edge a b ∧ edge a c ∧ edge a d ∧ edge b c ∧ edge b d ∧ edge c d := by
  obtain ⟨g,e1,e2,e3⟩ := mem_filter.mp h
  obtain ⟨t,e4,e5⟩ := mem_filter.mp (mem_product.mp g).2
  exact ⟨e1,e2,e3,e4,e5,(mem_filter.mp (mem_product.mp t).2).2⟩

omit [NormedSpace ℝ E] in
theorem MinDegree.blocks {s : Finset E} (h : MinDegree s)
    {m : ℕ} (pos : 0 < m) (large : crest m ≤ #s) : ∃ p, Blocks s m p := by
  obtain ⟨A,sa,ca,B,sb,cb,C,sc,cc,D,sd,cd,g⟩ :=
    box_of_dense m (Quads.sub s) large h.dense
  obtain ⟨a,ha⟩ := card_pos.mp (ca.symm ▸ pos : 0 < #A)
  obtain ⟨b,hb⟩ := card_pos.mp (cb.symm ▸ pos : 0 < #B)
  obtain ⟨c,hc⟩ := card_pos.mp (cc.symm ▸ pos : 0 < #C)
  obtain ⟨d,hd⟩ := card_pos.mp (cd.symm ▸ pos : 0 < #D)
  have ab : Across A B := fun x hx y hy => (Quads.all (g _ hx _ hy _ hc _ hd)).1
  have ac : Across A C := fun x hx y hy => (Quads.all (g _ hx _ hb _ hy _ hd)).2.1
  have ad : Across A D := fun x hx y hy => (Quads.all (g _ hx _ hb _ hc _ hy)).2.2.1
  have bc : Across B C := fun x hx y hy => (Quads.all (g _ ha _ hx _ hy _ hd)).2.2.2.1
  have bd : Across B D := fun x hx y hy => (Quads.all (g _ ha _ hx _ hc _ hy)).2.2.2.2.1
  have ce : Across C D := fun x hx y hy => (Quads.all (g _ ha _ hb _ hx _ hy)).2.2.2.2.2
  refine ⟨![A,B,C,D],?_,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact sa | exact sb | exact sc | exact sd
  · intro i
    fin_cases i <;> first | exact ca | exact cb | exact cc | exact cd
  intro i j ne
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact ab | exact ac | exact ad | exact bc | exact bd | exact ce
    | exact ab.rev | exact ac.rev | exact ad.rev | exact bc.rev | exact bd.rev | exact ce.rev
end Brass
