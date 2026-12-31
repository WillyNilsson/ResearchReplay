module

public import Nilsson.PairRank
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A rank- and tolerance-dependent size threshold uniform in all spaces,
other fixed vectors and bilinear maps. -/
@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open Module

theorem size_cutoff (d L : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, d ≤ n ∧ ∀ (m t : ℕ), m ≤ d → n ≤ t →
      (2:ℝ)^(m + (2*L+2)) / t < δ ^ (2^(2*L)) ∧ (2:ℝ)^(m+2) / t ≤ 1/2 := by
  obtain ⟨a,ha⟩ := exists_nat_gt ((2:ℝ)^(d + (2*L+2)) / δ ^ (2^(2*L)))
  obtain ⟨b,hb⟩ := exists_nat_gt ((2:ℝ)^(d+2) / (1/2))
  refine ⟨d+a+b+1, by omega, ?_⟩
  intro m t hm ht
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have aux (l : ℕ) (z : ℝ) (hz : 0 < z) (h : (2:ℝ)^(d+l)/z < t) :
      (2:ℝ)^(m+l)/t < z := by
    apply (div_lt_iff₀ ht').mpr
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.add_le_add_right hm l)) ((div_lt_iff₀' hz).mp h)
  exact ⟨aux _ _ (by positivity) (ha.trans_le (by exact_mod_cast (show a ≤ t by omega))),
    (aux _ _ (by norm_num) (hb.trans_le (by exact_mod_cast (show b ≤ t by omega)))).le⟩

theorem dimension_card_le (E : Type*) [AddCommGroup E] [Module F E] [Fintype E] :
    finrank F E ≤ Fintype.card E := by
  simpa using Fintype.card_le_of_injective _ (finBasis F E).injective

theorem tuple_exists (J E : Type*) [Fintype J] [AddCommGroup E] [Module F E] [Fintype E]
    (h : Fintype.card J ≤ finrank F E) : Nonempty {v : J → E // LinearIndependent F v} := by
  let e := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb h)
  exact ⟨⟨_,(finBasis F E).linearIndependent.comp _ e.injective⟩⟩

end Nilsson.Obstruction
