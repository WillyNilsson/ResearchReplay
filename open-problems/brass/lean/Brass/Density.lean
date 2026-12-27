import Brass.Imports

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {α β : Type*} {s : Finset α} {t : Finset β} {m d : ℕ}

def clusterCost (d m : ℕ) := 2*d*(4*d)^m

theorem swap_count (V : Finset (α × β)) (s : Finset α) (t : Finset β) :
    (∑ x ∈ s, #(t.filter (fun y => (x,y) ∈ V))) =
    ∑ y ∈ t, #(s.filter (fun x => (x,y) ∈ V)) := by
  simp only [card_filter]
  exact sum_comm

theorem full_count {V : Finset (α × β)} (sub : V ⊆ s ×ˢ t) :
    #V = ∑ y ∈ t, #(s.filter (fun x => (x,y) ∈ V)) := by
  have e : (s ×ˢ t).filter (· ∈ V) = V := by ext a; simp; exact fun h => mem_product.mp (sub h)
  rw [← swap_count]
  calc
    #V = #((s ×ˢ t).filter (· ∈ V)) := by rw [e]
    _ = _ := by simp only [card_filter,sum_product]

theorem high_count {V : Finset (α × β)} (sub : V ⊆ s ×ˢ t)
    (size : 0 < #s) (dense : #s * #t ≤ d * #V) :
    ∃ B ⊆ t, #t ≤ 2*d*#B ∧ ∀ y ∈ B, #s ≤ 2*d*#(s.filter (fun x => (x,y) ∈ V)) := by
  let f y := #(s.filter (fun x => (x,y) ∈ V))
  let p y := #s ≤ 2*d*f y
  let B := t.filter p
  refine ⟨B,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have b : ∀ y ∈ t, 2*d*f y ≤ #s + (if p y then #s * (2*d) else 0) := by
    intro y _
    by_cases hy : p y
    · rw [if_pos hy,mul_comm #s]
      exact Nat.le_add_left _ _ |>.trans' (Nat.mul_le_mul_left _ (card_filter_le _ _))
    · rw [if_neg hy,add_zero]
      exact (lt_of_not_ge hy).le
  have k := sum_le_sum b
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at k
  change 2*d*(∑ y ∈ t, #(s.filter (fun x => (x,y) ∈ V))) ≤ #t * #s + #B * (#s * (2*d)) at k
  rw [← full_count sub] at k
  apply Nat.le_of_mul_le_mul_left _ size
  linarith

end Brass
