import Bidual.Basic

/-!
# Truncations and elementary fields
-/
noncomputable section
open Finset
namespace Bidual

variable {x : Field} {u : ℝ} {S : Finset Jump}

def cut (n : ℕ) (x : Field) : Field := fun p => if p.2 ≤ n then x p else 0

lemma cut_valid (hx : Valid x) (n : ℕ) : Valid (cut n x) := by
  intro p h
  simp [cut,hx p h]

lemma cut_ends (x : Field) (n : ℕ) : Ends (cut n x) n := by
  intro p h
  simp [cut, not_le.mpr h]

lemma cut_tail (x : Field) (n : ℕ) : Starts (x - cut n x) n := by
  intro p h
  simp [cut, h]

lemma energy_split (x : Field) (S : Finset Jump) (p : Jump → Prop) [DecidablePred p] :
    energy x S = energy x (S.filter p) + energy x (S.filter fun e => ¬ p e) :=
  (sum_filter_add_sum_filter_not S p _).symm

lemma energy_le_of_supported (x : Field) (S : Finset Jump) (p : Jump → Prop) [DecidablePred p]
    (h : ∀ e ∈ S, ¬p e → e.diff x = 0) : energy x S = energy x (S.filter p) := by
  rw [energy_split x S p]
  suffices energy x (S.filter fun e => ¬ p e) = 0 by rw [this,add_zero]
  apply sum_eq_zero
  intro e he
  obtain ⟨he,hp⟩ := mem_filter.mp he
  simp [h _ he hp]

lemma energy_mono (x : Field) {S T : Finset Jump} (h : S ⊆ T) :
    energy x S ≤ energy x T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

lemma Bound.cut (h : Bound x u) (hx : Valid x) (n : ℕ) : Bound (cut n x) (2*u) := by
  intro S hs
  rw [two_mul, energy_split _ S (fun e => e.b ≤ n)]
  apply add_le_add
  · apply le_trans _ (h (S.filter (fun e => e.b ≤ n)) (hs.mono (filter_subset _ _)))
    apply sum_le_sum
    intro e he
    have hh := (mem_filter.mp he).2
    simp [Jump.diff, Bidual.cut, hh, e.ab.le.trans hh]
  · let T := S.filter fun e => ¬ e.b ≤ n
    let V := T.filter fun e => 0 < e.a ∧ e.a ≤ n
    have hv : ∀ e ∈ V, e ∈ S ∧ n < e.b ∧ 0 < e.a ∧ e.a ≤ n := by
      intro e he
      simp only [V,T,mem_filter,not_le] at he
      exact ⟨he.1.1,he.1.2,he.2⟩
    let f : Jump → Jump := fun e => ⟨e.p,0,max 1 e.a,by omega⟩
    have hf : ∀ e ∈ V, ∀ d ∈ V, e ≠ d → (f e).Apart (f d) := by
      intro e he d hd hne
      obtain ⟨hes,hb,_,ha⟩ := hv e he
      obtain ⟨hds,hb',_,ha'⟩ := hv d hd
      rcases hs hes hds hne with h|h|h
      · exact .inl h
      · omega
      · omega
    change energy (Bidual.cut n x) T ≤ u
    rw [energy_le_of_supported _ T (fun e => 0 < e.a ∧ e.a ≤ n)]
    · apply le_trans _ (h _ (Good.image hf))
      rw [energy_image hf]
      apply sum_le_sum
      intro e he
      obtain ⟨_,hb,hp,ha⟩ := hv e he
      have hw : (f e).wt = 1 := by simp [Jump.wt,f]
      simp only [Jump.diff, hw]
      simp only [f, max_eq_right (show 1 ≤ e.a from hp), hx.zero, Bidual.cut, if_pos ha,
        if_neg (not_le.mpr hb), zero_sub, sub_zero, one_mul]
      have h' := e.wt_le
      have hh := e.wt_pos
      rw [mul_pow,neg_sq]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    · intro e he h'
      have hn := (mem_filter.mp he).2
      by_cases ha : e.a ≤ n
      · have ha' : e.a = 0 := by omega
        simp [Jump.diff,Bidual.cut,hn,ha',hx.zero]
      · simp [Jump.diff,Bidual.cut,hn,ha]

def spike (p : Site) : Field := fun q => if q = p then 1 else 0

lemma spike_valid {p : Site} (h : Live p) : Valid (spike p) := by
  intro q hq
  simp [spike, show q ≠ p from by rintro rfl; exact hq h]

lemma spike_ends (p : Site) : Ends (spike p) p.2 := by
  intro q hq
  simp [spike, show q ≠ p from by rintro rfl; exact lt_irrefl _ hq]

lemma Good.sum_unique (hs : Good S) (p : Jump → Prop) [DecidablePred p]
    (hu : ∀ e ∈ S, p e → ∀ f ∈ S, p f → e.Apart f → False)
    (hx : ∀ e ∈ S, p e → e.diff x ^ 2 ≤ 1) :
    energy x (S.filter p) ≤ 1 := by
  by_cases hn : (S.filter p).Nonempty
  · obtain ⟨e,he⟩ := hn
    obtain ⟨hes,hep⟩ := mem_filter.mp he
    unfold energy
    rw [sum_eq_single_of_mem e he]
    · exact hx _ hes hep
    · intro f hf hne
      obtain ⟨hfs,hfp⟩ := mem_filter.mp hf
      exact (hu f hfs hfp e hes hep (hs hfs hes hne)).elim
  · simp [energy,not_nonempty_iff_eq_empty.mp hn]

lemma spike_bound (p : Site) : Bound (spike p) 2 := by
  intro S h
  have hb (e : Jump) : e.diff (spike p) ^ 2 ≤ 1 := by
    have h1 := e.wt_le
    have h2 := e.wt_pos
    simp only [Jump.diff,spike]
    split <;> split <;> simp [abs_of_pos h2] <;> nlinarith
  rw [energy_split _ _ (fun e => (e.p,e.a) = p)]
  suffices energy (spike p) (S.filter (fun e => (e.p,e.a) = p)) ≤ 1 ∧
      energy (spike p) (S.filter (fun e => ¬ (e.p,e.a) = p)) ≤ 1 by linarith
  constructor
  · apply h.sum_unique _ _ (fun e _ _ => hb e)
    rintro e _ rfl f _ hf hf'
    obtain ⟨h1,h2⟩ := Prod.mk.inj hf
    rcases hf' with h|h|h
    · exact h (congrArg Label.m h1.symm)
    · exact (not_le.mpr e.ab) (h.trans_eq h2)
    · exact (not_le.mpr f.ab) (h.trans_eq h2.symm)
  · let T := S.filter fun e => ¬ (e.p,e.a) = p
    have ht : Good T := h.mono (filter_subset _ _)
    change energy (spike p) T ≤ 1
    rw [energy_le_of_supported _ T (fun e => (e.p,e.b) = p)]
    · apply ht.sum_unique _ _ (fun e _ _ => hb e)
      rintro e _ rfl f _ hf hf'
      obtain ⟨h1,h2⟩ := Prod.mk.inj hf
      rcases hf' with h|h|h
      · exact h (congrArg Label.m h1.symm)
      · exact (not_le.mpr f.ab) (h2.le.trans h)
      · exact (not_le.mpr e.ab) (h2.ge.trans h)
    · intro e he hn
      simp [Jump.diff,spike,hn,(mem_filter.mp he).2]

end Bidual

