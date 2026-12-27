import Scale.Search

/-! Three tests per ternary digit of the depth suffice at scale two. -/
noncomputable section
namespace Scale
open Mode Finset Classical

def CoversPairs (h : ℕ) (u : Finset Test) :=
  ∀ d e : ℕ, d<h → e<h → ∃ t ∈ u, t d = sum ∧ t e = modeAt d e

theorem pair_suite {h : ℕ} {u : Finset Test} (hu : CoversPairs h u) :
    Suite 2 h u := by
  intro s d hd hs hc
  by_cases hh : ∃ e ∈ s, d ≠ e
  · obtain ⟨e,he,hne⟩ := hh
    have hsub : ({d,e} : Finset ℕ) ⊆ s := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl|rfl <;> assumption
    have hEq : ({d,e} : Finset ℕ) = s :=
      eq_of_subset_of_card_le hsub (by rw [card_pair hne]; exact hc)
    obtain ⟨t,ht,td,te⟩ := hu d e (hs _ hd) (hs _ he)
    exact ⟨t,ht,by rw [← hEq]; simp [Fits,td,te]⟩
  obtain ⟨t,ht,td,_⟩ := hu d d (hs _ hd) (hs _ hd)
  refine ⟨t,ht,?_⟩
  intro i hi
  have he : d=i := by by_contra h; exact hh ⟨i,hi,h⟩
  rw [← he,td,mode_self]

def digit (d : ℕ) : Test := fun i ↦ modeAt d (i%3)
def firstDigit : Finset Test := (range 3).image digit
def restDigits (t : Test) : Test := fun i ↦ t (i/3)

theorem firstDigit_card : firstDigit.card ≤ 3 := by
  unfold firstDigit
  exact card_image_le.trans (card_range _).le

theorem firstDigit_spec (d e : ℕ) (he : d/3 = e/3) :
    ∃ t ∈ firstDigit, t d = sum ∧ t e = modeAt d e := by
  refine ⟨digit (d%3),mem_image_of_mem digit (mem_range.mpr (by omega)),?_,?_⟩
  · exact mode_self _
  unfold digit modeAt
  have h₁ : e%3 < d%3 ↔ e<d := by omega
  have h₂ : e%3 = d%3 ↔ e=d := by omega
  simp only [h₁,h₂]

theorem ternary (n : ℕ) (hn : 0 < n) :
    ∃ u : Finset Test, CoversPairs (3^n) u ∧ u.card ≤ 3*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      refine ⟨firstDigit,?_,by simpa using firstDigit_card⟩
      intro d e hd he
      change d < 3 at hd
      change e < 3 at he
      exact firstDigit_spec _ _ (by omega)
    obtain ⟨v,hv,cv⟩ := ih (by omega)
    refine ⟨firstDigit ∪ v.image restDigits,?_,?_⟩
    · intro d e hd he
      by_cases div : d/3=e/3
      · obtain ⟨t,ht,h₁,h₂⟩ := firstDigit_spec d e div
        exact ⟨t,mem_union_left _ ht,h₁,h₂⟩
      rw [pow_succ] at hd he
      obtain ⟨t,ht,h₁,h₂⟩ := hv (d/3) (e/3) (by omega) (by omega)
      refine ⟨restDigits t,mem_union_right _ (mem_image_of_mem _ ht),h₁,?_⟩
      unfold restDigits
      have ha : e/3 < d/3 ↔ e<d := by omega
      have hb : e/3 = d/3 ↔ e=d := by omega
      simp only [h₂,modeAt,ha,hb]
    exact (card_union_le _ _).trans
      ((Nat.add_le_add firstDigit_card (card_image_le.trans cv)).trans (by omega))

theorem scale_two {k n : ℕ} (hn : 0 < n) (hk : k < 2^(3^n)) :
    Periodic k 2 (8^n) (diameter k 2) (period k 2) := by
  obtain ⟨u,hu,cu⟩ := ternary n hn
  apply color_by_tests (by decide) hk (pair_suite hu)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) cu).trans
    (by rw [pow_mul]; exact le_rfl)

end Scale
