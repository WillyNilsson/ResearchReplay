import Cube.Incidences

/-! Precise external random-sign estimates used in the sharp lower bound. -/

namespace Cube

open Finset Submodule
open scoped Classical

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

def extra (V : Finset E) (j : ℕ) :=
  (V.powersetCard j).filter fun A => j < (closure V A).card

def dependent (V : Finset E) (j : ℕ) :=
  (V.powersetCard j).filter fun A : Finset E => ¬ LinearIndepOn ℝ id (A : Set E)

omit [DecidableEq E] in
theorem denseAt_extra {V : Finset E} {t j : ℕ} (ht : j ≤ t) :
    denseAt V t j ⊆ extra V j := by
  intro A ha
  obtain ⟨hai, hc⟩ := mem_filter.mp ha
  obtain ⟨he, hu⟩ := mem_dense.mp hai
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(mem_independent.mp he).1, hc⟩, ht.trans_lt hu⟩

/-- Add one further vector in the span and charge to a dependent set. -/
theorem extra_le_dependent (V : Finset E) (j : ℕ) :
    (extra V j).card ≤ (dependent V (j+1)).card * (j+1) := by
  have he : ((dependent V (j+1)).sigma id).card = (dependent V (j+1)).card * (j+1) := by
    rw [card_sigma]
    exact sum_const_nat fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  rw [← he]
  apply card_le_card_of_surjOn (fun p : (Σ _ : Finset E, E) => p.1.erase p.2)
  intro A ha
  obtain ⟨hp, hc⟩ := mem_filter.mp ha
  obtain ⟨hu, hcard⟩ := mem_powersetCard.mp hp
  have hn : ¬ closure V A ⊆ A := fun h => hc.not_ge ((card_le_card h).trans_eq hcard)
  obtain ⟨x, hx, hxa⟩ := not_subset.mp hn
  obtain ⟨hxv, hs⟩ := mem_closure.mp hx
  have hd : insert x A ∈ dependent V (j+1) := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hxv hu, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem hxa, hcard]
    · rw [coe_insert]
      intro hi
      have hh := hi.notMem_span_of_insert hxa
      rw [Set.image_id] at hh
      exact hh hs
  exact ⟨⟨insert x A, x⟩, mem_sigma.mpr ⟨hd, mem_insert_self _ _⟩, erase_insert hxa⟩

/-- The three estimates supplied by Xie's Theorems 1, 3 and 7, after
identifying antipodes and conditioning on distinctness. These are explicit
hypotheses, to be used in sufficiently large dimensions. -/
structure SignEstimates (V : Finset E) (n : ℕ) (η : ℝ) : Prop where
  total : V.card.choose (n-1) ≤ (chambers V).card
  top : 16 * (extra V (n-1)).card ≤ V.card.choose (n-1)
  dep : ∀ j ≤ n-1, (V.card : ℝ) * (dependent V j).card ≤
      η^n * (V.card.choose j : ℝ)

theorem SignEstimates.low {V : Finset E} {n t j : ℕ} {η : ℝ}
    (hx : SignEstimates V n η) (hη : 0 < η) (hv : 0 < V.card) (hj : j < n-1) (ht : j ≤ t) :
    ((denseAt V t j).card : ℝ) ≤ η^n * (V.card.choose j : ℝ) := by
  have he : ((denseAt V t j).card : ℝ) ≤ (dependent V (j+1)).card * ((j : ℝ)+1) := by
    exact_mod_cast (card_le_card (denseAt_extra ht)).trans (extra_le_dependent V j)
  have hc : ((V.card.choose (j+1)) : ℝ) * ((j : ℝ)+1) =
      (V.card.choose j : ℝ) * ((V.card - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq V.card j
  have hh : ((V.card - j : ℕ) : ℝ) ≤ V.card := by exact_mod_cast Nat.sub_le V.card j
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (V.card : ℝ))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hx.dep _ hj) (by positivity)).trans ?_
  rw [mul_assoc, hc, ← mul_assoc, mul_comm (V.card : ℝ)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end
end Cube
