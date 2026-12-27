import Brass.Density

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {α β : Type*} {s : Finset α} {t : Finset β} {m d : ℕ} {V : Finset (α × β)}

theorem pick_one (size : 0 < #s)
    (many : ∀ y ∈ t, #s ≤ d*#(s.filter (fun x => (x,y) ∈ V))) :
    ∃ x ∈ s, #t ≤ d*#(t.filter (fun y => (x,y) ∈ V)) := by
  apply exists_le_of_sum_le (card_pos.mp size)
  rw [← mul_sum,swap_count,sum_const,smul_eq_mul,mul_comm]
  simpa only [sum_const,smul_eq_mul,mul_sum] using sum_le_sum many

theorem pick_more (pos : 0 < d) (size : 4*d*m < #s)
    (many : ∀ y ∈ t, #s ≤ 2*d*#(s.filter (fun x => (x,y) ∈ V))) :
    ∃ A ⊆ s, #A=m ∧ ∃ B ⊆ t, #t ≤ (4*d)^m * #B ∧ ∀ x ∈ A, ∀ y ∈ B, (x,y) ∈ V := by
  induction m with
  | zero =>
    exact ⟨∅,empty_subset _,rfl,t,Subset.rfl,by simp,by simp⟩
  | succ m ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨A,sa,ca,B,sb,cb,v⟩ := ih (by omega)
    have cs : #A < #s := calc
      #A = m := ca
      _ ≤ 4*d*m := Nat.le_mul_of_pos_left m (by positivity)
      _ < #s := by omega
    have haveMore : ∀ y ∈ B, #(s\A) ≤ 4*d*#((s\A).filter (fun x => (x,y) ∈ V)) := by
      intro y hy
      have g := many y (sb hy)
      let f x := (x,y) ∈ V
      have k := card_le_card_sdiff_add_card (s:=s.filter f) (t:=A)
      have e : s.filter f \ A ⊆ (s\A).filter f := by
        intro z hz
        simp [and_assoc,and_left_comm,and_comm] at hz ⊢
        exact hz
      have j := k.trans (Nat.add_le_add_right (card_le_card e) _)
      rw [ca] at j
      refine (card_le_card sdiff_subset).trans ?_
      change #s ≤ 4*d*#((s\A).filter f)
      change #s ≤ 2*d*#(s.filter f) at g
      linarith [Nat.mul_le_mul_left (4*d) j]
    obtain ⟨x,hx,cx⟩ := pick_one
      (show 0 < #(s\A) by rw [card_sdiff_of_subset sa]; omega) haveMore
    obtain ⟨xs,xa⟩ := mem_sdiff.mp hx
    refine ⟨insert x A,insert_subset xs sa,by rw [card_insert_of_notMem xa,ca],
      B.filter (fun y => (x,y) ∈ V),(filter_subset _ _).trans sb,?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact cb.trans (Nat.mul_le_mul_left _ cx)
    intro w hw z hz
    obtain ⟨zB,e⟩ := mem_filter.mp hz
    rcases mem_insert.mp hw with rfl|a
    · exact e
    · exact v _ a _ zB

theorem one_block (sub : V ⊆ s ×ˢ t) (pos : 0 < d)
    (size : 4*d*m < #s) (dense : #s * #t ≤ d * #V) :
    ∃ A ⊆ s, #A=m ∧ ∃ B ⊆ t, #t ≤ clusterCost d m * #B ∧ ∀ x ∈ A, ∀ y ∈ B, (x,y) ∈ V := by
  obtain ⟨U,su,cu,j⟩ := high_count sub (by omega) dense
  obtain ⟨A,sa,ca,B,sb,cb,e⟩ := pick_more pos size j
  refine ⟨A,sa,ca,B,sb.trans su,?_,e⟩
  rw [clusterCost,mul_assoc]
  exact cu.trans (Nat.mul_le_mul_left _ cb)

end Brass
