import Cube.Density

/-! A deterministic chamber-count lower bound for arbitrary covers by forms. -/

namespace Cube

open Finset Submodule Module
open scoped Classical

noncomputable section

variable {E M : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [Fintype M]
  {V : Finset E} {a : M → Form E}

theorem touching_trivial (V : Finset E) (h : Form E) :
    (touching V h).card ≤ 2 ^ (ties V h).card := by
  refine (touching_count V h).trans ?_
  rw [← card_powerset]
  exact card_le_card (filter_subset _ _)

/-- Low-incidence forms cover at most 2^k chambers each. -/
theorem low_count (V : Finset E) (a : M → Form E) (k : ℕ) :
    ((univ.filter fun z => (ties V (a z)).card < k).biUnion
      fun z => touching V (a z)).card ≤ Fintype.card M * 2 ^ k := by
  let L := univ.filter fun z => (ties V (a z)).card < k
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ L, 2 ^ k := by
      exact sum_le_sum fun z hz => (touching_trivial V (a z)).trans
        (Nat.pow_le_pow_right (by decide) (mem_filter.mp hz).2.le)
    _ = L.card * 2 ^ k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _ |>.trans_eq card_univ)

/-- A finite inequality. The number of chambers is bounded by the cost of the
individual forms and a purely combinatorial statistic of the arrangement. -/
theorem Covers.count [FiniteDimensional ℝ E] (hc : Covers V a)
    (hV : span ℝ (V : Set E) = ⊤) (hn : 0 < finrank ℝ E) (t : ℕ) :
    (chambers V).card ≤
      Fintype.card M * 2 ^ (t + 2 * finrank ℝ E) + 4 * densePairs V t := by
  let k := t + 2 * finrank ℝ E
  let L := univ.filter fun z => (ties V (a z)).card < k
  let P := L.biUnion fun z => touching V (a z)
  let Q := (rich V t).biUnion (incident V)
  have he : chambers V ⊆ P ∪ Q := by
    intro S hs
    obtain ⟨z, hz, ht⟩ := hc S hs
    by_cases h : (ties V (a z)).card < k
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨z, mem_filter.mpr ⟨mem_univ _, h⟩, mem_touching.mpr ⟨hs, ht⟩⟩)
    obtain ⟨g, hg, ht', hge⟩ := more_ties hV hz ht
    have hr : ties V g ∈ rich V t := mem_rich.mpr ⟨(not_lt.mp h).trans hge, g, hg⟩
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨_, hr, mem_filter.mpr ⟨hs, g, hg, ht'⟩⟩)
  exact (card_le_card he).trans ((card_union_le P Q).trans
    (Nat.add_le_add (low_count V a k) (incident_count hn V t)))

end
end Cube
