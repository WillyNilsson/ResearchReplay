import Cube.Greedy

/-! Conditional on a rank-witnessing minor, an exceptional table
forces all remaining rows into a small set chosen from a short list. -/

namespace Cube.Table

open Finset
open scoped Classical

noncomputable section

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  {T : R → Row C} {B : Finset R} {m t : ℕ} {ρ : ℝ}

def traps (U : R → Row C) (m t : ℕ) (ρ : ℝ) : Finset (Finset (Row C)) :=
  ((candidates U).image rows ∪
    ((thin U (2*m)).powersetCard t).image allowed).filter
    (fun H => (H.card : ℝ) ≤ ρ * 2 ^ Fintype.card C)

def trapCount (j m t : ℕ) : ℕ := 2^j + ((j+1)^(2*m) * 2^(2*m))^t

theorem traps_card (ht : full T) (m t : ℕ) (ρ : ℝ) :
    (traps T m t ρ).card ≤ 2 ^ Fintype.card R +
      ((Fintype.card C + 1)^(2*m) * 2^(2*m))^t := by
  refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add (card_image_le.trans (candidate_count T)) (card_image_le.trans ?_)
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (ht.thin_bound _) _)

def threshold (m t : ℕ) : ℕ := 2^(t*(2*m)+1)

def bad (T : R → Row C) (L : ℕ) : Prop :=
  full T ∧ Fintype.card R * L < (candidates T).card

theorem trap_exists (hc : Fintype.card C < Fintype.card R)
    (ht : bad T (threshold m t)) (hb : full (restrict T B))
    (hm : SmallChance ρ m) (hp : (3/4 : ℝ)^t ≤ ρ) :
    ∃ H ∈ traps (restrict T B) m t ρ, ∀ i, T i ∈ H := by
  have he (z : C → ℝ) (hz : z ∈ candidates T) : z ∈ candidates (restrict T B) :=
    hb.mem_candidates.mpr fun i => (ht.1.mem_candidates.mp hz) i.val
  by_cases h : ∃ z ∈ candidates T, 2*m ≤ (supp z).card
  · obtain ⟨z, hz, hlarge⟩ := h
    exact ⟨rows z, mem_filter.mpr ⟨mem_union_left _
      (mem_image.mpr ⟨z, he z hz, rfl⟩), chance_large hm hlarge⟩,
      fun i => mem_rows.mpr (ht.1.mem_candidates.mp hz i)⟩
  have hz : candidates T ⊆ thin (restrict T B) (2*m) := by
    intro z hzt
    refine mem_filter.mpr ⟨he z hzt, le_of_not_gt (fun hle => ?_)⟩
    exact h ⟨z, hzt, hle.le⟩
  have hg := lt_of_le_of_lt (Nat.mul_le_mul_right (threshold m t) hc) ht.2
  obtain ⟨W, hw, hcard, hpass⟩ := hb.greedy hz (t := t) hg
  refine ⟨allowed W, mem_filter.mpr ⟨mem_union_right _ ?_, ?_⟩, ?_⟩
  · exact mem_image.mpr ⟨W, mem_powersetCard.mpr ⟨hw.trans hz, hcard⟩, rfl⟩
  · exact hpass.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  · exact fun i => mem_allowed.mpr fun z hzw => ht.1.mem_candidates.mp (hw hzw) i

/-- Tables with prescribed exposed rows, remaining rows constrained to H. -/
def pool (B : Finset R) (U : B → Row C) (H : Finset (Row C)) : Finset (R → Row C) :=
  univ.filter fun T => restrict T B = U ∧ ∀ i ∉ B, T i ∈ H

theorem pool_card (B : Finset R) (U : B → Row C) (H : Finset (Row C)) :
    (pool B U H).card ≤ H.card ^ (Fintype.card R - B.card) := by
  let S := Fintype.piFinset (fun _ : (Bᶜ : Finset R) => H)
  have he : S.card = H.card ^ (Fintype.card R - B.card) := by
    rw [show S = _ from rfl, Fintype.card_piFinset, prod_const, card_univ,
      Fintype.card_coe, card_compl]
  rw [← he]
  apply card_le_card_of_injOn (fun T => restrict T Bᶜ)
  · intro T ht
    exact Fintype.mem_piFinset.mpr fun i => (mem_filter.mp ht).2.2 i.val (mem_compl.mp i.property)
  · intro T ht T' ht' h
    funext i
    by_cases hi : i ∈ B
    · exact congrFun ((mem_filter.mp ht).2.1.trans (mem_filter.mp ht').2.1.symm) ⟨i, hi⟩
    · exact congrFun h ⟨i, mem_compl.mpr hi⟩

end
end Cube.Table
