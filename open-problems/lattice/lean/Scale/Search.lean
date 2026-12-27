import Scale.Anchors
import Scale.Witness
import Mathlib.Data.Fintype.BigOperators

/-! Midpoint search on arbitrary bit strings. End values certify a descent
    without any monotonicity hypothesis. -/
namespace Scale
open Finset
variable {k L h : ℕ}

def tree (b : ℕ → Bool) : (h : ℕ) → ℕ → Tree h
  | 0, _ => Tree.leaf
  | n+1, z =>
    Tree.node (b (z+2^n)) (tree b n z) (tree b n (z+2^n))

theorem search_descent (b : ℕ → Bool) (n z : ℕ) (hl : b z = true)
    (hr : b (z+2^n) = false) : Descent b (z+(tree b n z).out) := by
  induction n generalizing z with
  | zero =>
    simp only [pow_zero] at hr
    simpa [Descent,tree,Tree.out] using And.intro hl hr
  | succ n ih =>
    rw [pow_succ, Nat.mul_two, ← Nat.add_assoc] at hr
    rw [tree,Tree.out]
    split
    · rename_i h
      rw [← Nat.add_assoc]
      exact ih _ h hr
    rename_i h
    exact ih _ hl (by simpa using h)

theorem split_diff (b b' : ℕ → Bool) {z i w : ℕ} (a : z < i) (e : i < w) :
    difference (Ioo z w) b b' =
      difference (Ioo z i) b b' + difference (Ioo i w) b b' +
      (if b i = b' i then 0 else 1) := by
  have hh : Ioo z w = insert i (Ioo z i ∪ Ioo i w) := by
    ext x; simp only [mem_insert, mem_union, mem_Ioo]; omega
  let f (s : Finset ℕ) := s.filter fun t ↦ b t ≠ b' t
  have ds : Disjoint (f (Ioo z i)) (f (Ioo i w)) := by
    rw [disjoint_left]
    intro t ht hs
    simp only [f,mem_filter,mem_Ioo] at ht hs
    omega
  have ni : i ∉ f (Ioo z i) ∪ f (Ioo i w) := by simp [f]
  unfold difference
  rw [hh,filter_insert,filter_union]
  split
  · rw [card_insert_of_notMem ni,card_union_of_disjoint ds]
  rw [card_union_of_disjoint ds, if_pos (by by_contra; contradiction),Nat.add_zero]

theorem tree_cost (b b' : ℕ → Bool) (n z : ℕ) :
    Tree.cost (tree b n z) (tree b' n z) = difference (Ioo z (z+2^n)) b b' := by
  induction n generalizing z with
  | zero =>
    have he : Ioo z (z+2^0) = ∅ := by
      ext i; simp only [pow_zero, mem_Ioo, notMem_empty, iff_false]; omega
    rw [he]; simp [tree,Tree.cost,difference]
  | succ n ih =>
    rw [pow_succ, Nat.mul_two, ← Nat.add_assoc, tree, tree, Tree.cost, ih, ih]
    have p : 0 < 2^n := Nat.pow_pos (by decide)
    exact (split_diff b b' (Nat.lt_add_of_pos_right p)
      (Nat.lt_add_of_pos_right p)).symm

def Suite (L h : ℕ) (tests : Finset Test) : Prop :=
  ∀ (s : Finset ℕ) (d : ℕ), d ∈ s → (∀ i ∈ s, i < h) → s.card ≤ L →
    ∃ t ∈ tests, Fits s d t

theorem color_by_tests (hL : 0 < L) (hk : k < 2^h)
    {tests : Finset Test} (hu : Suite L h tests) {q : ℕ}
    (hq : 2^tests.card ≤ q) :
    Periodic k L q (diameter k L) (period k L) := by
  classical
  let R (b : ℕ → Bool) := tree b h 0
  let color (b : ℕ → Bool) (t : ↥tests) := Tree.eval t.val (R b)
  refine by_descent hL ?_ color (fun b ↦ (R b).out) ?_ ?_
  · simpa [Fintype.card_fun] using hq
  · intro b hb
    simpa [R] using search_descent b h 0 hb.1 (hb.2 _ (by omega))
  intro b b' _ _ hd hc
  by_contra hn
  obtain ⟨s,d,hds,hs,hs',hw⟩ := Tree.separate (R b) (R b') hn
  have ca : s.card ≤ L := hs'.trans (by unfold R; rw [tree_cost]; exact hd _)
  obtain ⟨t,ht,fit⟩ := hu s d hds hs ca
  exact hw t fit (congrFun hc ⟨t,ht⟩)

end Scale
