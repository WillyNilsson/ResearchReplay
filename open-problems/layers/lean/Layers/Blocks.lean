import Layers.Words

/-!
# Coupled layers

Sample a length, then that many tokens. The full construction samples
k such layers on each side. Its coupled version gives pairs at distance
at most one, whereas the two successive independent samples give
distance exactly k.
-/
noncomputable section
open Set Filter
namespace Layers

def layer : Ultrafilter Word := U >>= tuples

def levels := power layer

structure MatchRow (c : ℕ) (u v : Word) : Prop where
  over : c < u.length
  lt : u.length < v.length
  words : Twine u.length v.length v.length u v

theorem match_rows (c : ℕ) : Couple (MatchRow c) layer layer := by
  apply Couple.leftU
  filter_upwards [tailU c] with n hn
  apply Couple.rightU
  filter_upwards [tailU n] with m hm
  apply (twine n m m).mono
  intro u v h
  exact ⟨by rw [h.len1]; exact hn, by rw [h.len1,h.len2]; exact hm,
    by rw [h.len1,h.len2]; exact h⟩

structure Block (k c : ℕ) (x : ArrayOfWords) : Prop where
  valid : Valid x
  len : x.length = k
  over : ∀ w ∈ x, c < w.length

structure Aligned (k c : ℕ) (x y : ArrayOfWords) : Prop where
  block1 : Block k c x
  block2 : Block k c y
  rows (t : ℕ) : ∃ E : Finset ℕ, E.card ≤ 1 ∧ (t ≤ c → E = ∅) ∧
    ∀ i < k, i ∉ E → Good 1 t (row x i) (row y i)

variable {k c b : ℕ} {u v : Word} {x y : ArrayOfWords}

theorem Block.add (hx : Block k b x) (h1 : c < u.length) (h2 : u.length ≤ b)
    (h3 : ∀ a ∈ u, u.length < a) : Block (k+1) c (u::x) := by
  refine ⟨⟨?_⟩,congrArg Nat.succ hx.len, ?_⟩
  · intro i hi
    cases i with
    | zero => simpa [row] using h3
    | succ i =>
      simpa only [row, List.getD_cons_succ] using hx.valid.high i (Nat.lt_of_succ_lt_succ hi)
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h1
    · exact h1.trans (h2.trans_lt (hx.over _ hw))

theorem Aligned.add (h : Aligned k b x y) (hu : MatchRow c u v)
    (hb : v.length ≤ b) (hu' : ∀ a ∈ u, a ≤ b) (hv' : ∀ a ∈ v, a ≤ b) :
    Aligned (k+1) c (u::x) (v::y) := by
  refine ⟨h.block1.add hu.over (hu.lt.le.trans hb)
      (fun a ha ↦ hu.lt.trans (hu.words.above1 a ha)),
    h.block2.add (hu.over.trans hu.lt) hb hu.words.above2, ?_⟩
  intro t
  obtain ⟨E,hE,h0,he⟩ := h.rows t
  by_cases ht : t ≤ b
  · have hs (i : ℕ) (hi : i < k) : Good 1 t (row x i) (row y i) :=
      he i hi (by simp [h0 ht])
    by_cases hl : t ≤ c
    · refine ⟨∅,by simp,by simp,?_⟩
      intro i hi _
      cases i with
      | zero =>
        have ha := hl.trans_lt hu.over
        have hq := ha.trans hu.lt
        exact Or.inr (Or.inr ⟨ha,hq,hu.words.cap ha.le hq.le⟩)
      | succ i => exact hs i (Nat.lt_of_succ_lt_succ hi)
    · refine ⟨{0},by simp,fun hn ↦ (hl hn).elim,?_⟩
      rintro (_|i) hi hn
      · simp at hn
      · exact hs i (Nat.lt_of_succ_lt_succ hi)
  · refine ⟨E.image Nat.succ,Finset.card_image_le.trans hE,?_,?_⟩
    · have := hu.lt
      have := hu.over
      omega
    · intro i hi hn
      cases i with
      | zero =>
        have hm : b ≤ t := by omega
        exact Or.inr (Or.inl ⟨⟨hu.lt.le.trans (hb.trans hm),fun a ha ↦ (hu' a ha).trans hm⟩,
          ⟨hb.trans hm,fun a ha ↦ (hv' a ha).trans hm⟩⟩)
      | succ i =>
        exact he i (Nat.lt_of_succ_lt_succ hi) (fun h' ↦ hn (Finset.mem_image_of_mem _ h'))

theorem Aligned.near (h : Aligned k c x y) : gap x y ≤ 1 := by
  apply gap_le.mpr
  refine ⟨by simp,?_,?_⟩
  · simp [h.block1.len,h.block2.len]
  · intro _ t
    obtain ⟨E,hE,_,hh⟩ := h.rows t
    exact ⟨E,hE,fun i hi hn ↦ hh i (hi.trans_eq h.block1.len) hn⟩

theorem aligned (k c : ℕ) : Couple (Aligned k c) (levels k) (levels k) := by
  induction k generalizing c with
  | zero =>
    have h : Block 0 c [] := ⟨⟨by simp⟩, rfl, by simp⟩
    exact .leaf ⟨h,h,fun _ ↦ ⟨∅, by simp, by simp, by simp⟩⟩
  | succ k ih =>
    unfold levels
    rw [power]
    apply (match_rows c).compose
    intro u v huv
    obtain ⟨r, hr⟩ := u.finite_toSet.bddAbove
    obtain ⟨s, hs⟩ := v.finite_toSet.bddAbove
    let b := v.length + r + s
    apply (ih b).compose
    intro x y he
    exact .leaf (he.add huv (by unfold b; omega)
      (fun a ha ↦ (hr ha).trans (by unfold b; omega))
      (fun a ha ↦ (hs ha).trans (by unfold b; omega)))

theorem typical (k c : ℕ) : ∀ᶠ x in levels k, Block k c x :=
  (aligned k c).project fun _ _ h ↦ h.block1

theorem separated (k : ℕ) :
    ∀ᶠ x in levels k, ∀ᶠ y in levels k, Block k 0 x ∧ Block k 0 y ∧ gap x y = k := by
  filter_upwards [typical k 0] with x hx
  obtain ⟨t, ht⟩ := (x.finite_toSet.image List.length).bddAbove
  filter_upwards [typical k 0, typical k t] with y hy hy'
  refine ⟨hx,hy,le_antisymm (gap_same hx.len hy.len) ?_⟩
  obtain ⟨E,hE,he⟩ := (fits_gap x y).rows (hx.len.trans hy.len.symm) t
  have hh : Finset.range k ⊆ E := by
    intro i hi
    have hix : i < x.length := (Finset.mem_range.mp hi).trans_eq hx.len.symm
    have hiy : i < y.length := (Finset.mem_range.mp hi).trans_eq hy.len.symm
    have hs : (row x i).length ≤ t := ht ⟨row x i,row_mem hix,rfl⟩
    have hl := hy'.over _ (row_mem hiy)
    by_contra hn
    rcases he i hix hn with heq | ⟨_,hs'⟩ | ⟨hl',_⟩
    · rw [heq] at hs
      exact hl.not_ge hs
    · exact hl.not_ge hs'.1
    · exact hl'.not_ge hs
  simpa using (Finset.card_le_card hh).trans hE

end Layers

