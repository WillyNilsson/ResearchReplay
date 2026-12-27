import Scale.Tree

/-! A recursive proof of the parity-test lemma. -/
namespace Scale
open Mode

def addRoot (s : Finset ℕ) (u : ℕ) :=
  if u = 0 then liftSet s else insert 0 (liftSet s)

theorem root_subset (s : Finset ℕ) (u : ℕ) : liftSet s ⊆ addRoot s u := by
  unfold addRoot
  split
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert _ _

theorem root_mem (s : Finset ℕ) {u : ℕ} (hu : u ≠ 0) : 0 ∈ addRoot s u := by
  simp [addRoot,hu]

theorem root_card (s : Finset ℕ) (u : ℕ) : (addRoot s u).card ≤ s.card + u := by
  have a := lift_card s
  have b := Finset.card_insert_le 0 (liftSet s)
  unfold addRoot
  split <;> omega

theorem root_bound {s : Finset ℕ} {h : ℕ}
    (hs : ∀ i ∈ s, i < h) (u : ℕ) : ∀ j ∈ addRoot s u, j < h+1 := by
  unfold addRoot
  split
  · exact lift_bound hs
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|e
  · omega
  · exact lift_bound hs j e

def Witness (h n : ℕ) (P : Test → Prop) : Prop :=
  ∃ (s : Finset ℕ) (d : ℕ), d ∈ s ∧ (∀ i ∈ s, i<h) ∧ s.card ≤ n ∧
    ∀ t, Fits s d t → P t

theorem Witness.step {h n : ℕ} {P Q : Test → Prop} (hp : Witness h n P)
    (u : ℕ)
    (imply : ∀ t, P (after t) → (u ≠ 0 → t 0 = Mode.read) → Q t) :
    Witness (h+1) (n+u) Q := by
  obtain ⟨s,d,hd,hs,hc,hw⟩ := hp
  refine ⟨addRoot s u,d+1,root_subset _ _ (lift_mem hd),root_bound hs u,
    (root_card s u).trans (Nat.add_le_add_right hc u),?_⟩
  intro t ht
  apply imply
  · exact hw _ (fits_after fun i hi ↦ ht i (root_subset _ _ hi))
  intro hu
  simpa [modeAt] using ht 0 (root_mem s hu)

namespace Tree
variable {h : ℕ}

theorem ignored (a b : Tree h) :
    ∃ s : Finset ℕ, (∀ i ∈ s, i<h) ∧ s.card ≤ cost a b ∧
      ∀ t : Test, (∀ i ∈ s, t i = skip) → eval t a = eval t b := by
  induction a with
  | leaf => cases b; exact ⟨∅,by simp,by simp, fun _ _ ↦ rfl⟩
  | @node h x l r hl hr =>
    cases b with
    | node y l' r' =>
      obtain ⟨s,hs,cs,es⟩ := hl l'
      obtain ⟨v,hv,cv,ev⟩ := hr r'
      have hs' : ∀ i ∈ s ∪ v, i<h := by
        intro i hi
        exact (Finset.mem_union.mp hi).elim (hs i) (hv i)
      let u := if x=y then 0 else 1
      refine ⟨addRoot (s ∪ v) u,root_bound hs' u,
        (root_card (s ∪ v) u).trans ?_, ?_⟩
      · exact Nat.add_le_add_right ((Finset.card_union_le s v).trans
          (Nat.add_le_add cs cv)) _
      intro t ht
      have hh : ∀ i ∈ s ∪ v, after t i = skip :=
        fun _ hi ↦ ht _ (root_subset _ _ (lift_mem hi))
      have lq := es (after t) fun i hi ↦ hh i (Finset.mem_union_left _ hi)
      have rq := ev (after t) fun i hi ↦ hh i (Finset.mem_union_right _ hi)
      simp only [eval,lq,rq]
      by_cases e : x=y
      · rw [e]
      have h0 := ht 0 (root_mem (s ∪ v) (show u ≠ 0 by simp [u,e]))
      rw [h0]

theorem root_diff {x y : Bool} (hne : x ≠ y) (l r l' r' : Tree h) :
    Witness (h+1) (cost (node x l r) (node y l' r'))
      (fun t ↦ eval t (node x l r) ≠ eval t (node y l' r')) := by
  obtain ⟨s,hs,cs,es⟩ := ignored l l'
  obtain ⟨v,hv,cv,ev⟩ := ignored r r'
  have hs' : ∀ i ∈ s ∪ v, i<h := by
    intro i hi
    exact (Finset.mem_union.mp hi).elim (hs i) (hv i)
  refine ⟨addRoot (s ∪ v) 1,0,root_mem _ (by decide),root_bound hs' _,?_,?_⟩
  · rw [cost, if_neg hne]
    exact (root_card _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le s v).trans (Nat.add_le_add cs cv)) _)
  intro t ht
  have h0 : t 0 = sum := by simpa using ht _ (root_mem (s ∪ v) (by decide))
  have hh : ∀ i ∈ s ∪ v, after t i = skip := by
    intro i hi
    simpa [after,modeAt] using ht (i+1) (root_subset _ _ (lift_mem hi))
  have lq := es (after t) fun i hi ↦ hh i (Finset.mem_union_left _ hi)
  have rq := ev (after t) fun i hi ↦ hh i (Finset.mem_union_right _ hi)
  simp only [eval,lq,rq,h0,ne_eq,Bool.xor_left_inj]
  exact hne

theorem separate (a b : Tree h) (hne : a.out ≠ b.out) :
    Witness h (cost a b) (fun t ↦ eval t a ≠ eval t b) := by
  induction a with
  | leaf => cases b; exact False.elim (hne rfl)
  | @node h x l r hl hr =>
    cases b with
    | node y l' r' =>
      by_cases e : x=y
      · subst y
        cases x
        · simp only [out, Bool.false_eq_true, if_false] at hne
          simp only [cost, if_true, Nat.add_zero]
          apply (hl l' hne).step (cost r r')
          intro t hx hy
          by_cases he : cost r r' = 0
          · have := (cost_zero r r').mp he
            subst r'
            cases hh : t 0 <;> simp [eval, hh, hx]
          simp [eval,hy he,hx]
        simp only [out, if_true, ne_eq, Nat.add_left_cancel_iff] at hne
        simp only [cost, if_true, Nat.add_zero]
        rw [Nat.add_comm (cost l l')]
        apply (hr r' hne).step (cost l l')
        intro t hx hy
        by_cases he : cost l l' = 0
        · have := (cost_zero l l').mp he
          subst l'
          cases hh : t 0 <;> simp [eval, hh, hx]
        simp [eval,hy he,hx]
      exact root_diff e _ _ _ _

end Tree
end Scale
