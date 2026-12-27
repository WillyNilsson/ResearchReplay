import Cube.Exposure

/-! A union bound over the exposed minor and the possible row sets. -/

namespace Cube.Table

open Finset
open scoped Classical

noncomputable section

theorem union_bound {I Z : Type*} [DecidableEq Z] {S : Finset I} {A : I → Finset Z}
    {b : ℝ} (h : ∀ i ∈ S, ((A i).card : ℝ) ≤ b) :
    ((S.biUnion A).card : ℝ) ≤ (S.card : ℝ) * b := by
  calc
    _ ≤ ((∑ i ∈ S, (A i).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum h

variable {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  {m t : ℕ} {ρ : ℝ} {B : Finset R}

def family (B : Finset R) (U : B → Row C) (m t : ℕ) (ρ : ℝ) :=
  (traps U m t ρ).biUnion (pool B U)

def window (C : Type*) [Fintype C] [DecidableEq C] (B : Finset R) (m t : ℕ) (ρ : ℝ) :=
  (univ.filter (fun U : B → Row C => full U)).biUnion fun U => family B U m t ρ

theorem family_bound (hρ : 0 < ρ) (hb : B.card = Fintype.card C)
    (U : B → Row C) (hu : full U) (m t : ℕ) :
    ((family B U m t ρ).card : ℝ) ≤
      trapCount (Fintype.card C) m t * (ρ * 2 ^ Fintype.card C) ^ (Fintype.card R - B.card) := by
  have hc : (traps U m t ρ).card ≤ trapCount (Fintype.card C) m t := by
    simpa [hb, trapCount] using traps_card hu m t ρ
  unfold family
  refine le_trans (union_bound ?_) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc : ((traps U m t ρ).card : ℝ) ≤ _) (by positivity))
  intro H hh
  have he : (H.card : ℝ) ≤ ρ * 2 ^ Fintype.card C := (mem_filter.mp hh).2
  exact le_trans (by exact_mod_cast pool_card B U H :
    ((pool B U H).card : ℝ) ≤ (H.card : ℝ) ^ (Fintype.card R - B.card))
    (pow_le_pow_left₀ (by positivity) he _)

theorem window_bound (hρ : 0 < ρ) (hb : B.card = Fintype.card C)
    (hc : Fintype.card C ≤ Fintype.card R) (m t : ℕ) :
    ((window C B m t ρ).card : ℝ) ≤ (trapCount (Fintype.card C) m t : ℝ) *
      ρ ^ (Fintype.card R - Fintype.card C) * ((2 : ℝ) ^ Fintype.card C) ^ Fintype.card R := by
  have hu : (univ.filter (fun U : B → Row C => full U)).card ≤
      (2 ^ Fintype.card C) ^ B.card := by
    simpa [Row] using card_filter_le univ (fun U : B → Row C => full U)
  unfold window
  refine (union_bound (fun U h => family_bound hρ hb U (mem_filter.mp h).2 m t)).trans ?_
  have hu' : ((univ.filter (fun U : B → Row C => full U)).card : ℝ) ≤
      ((2 : ℝ) ^ Fintype.card C) ^ B.card := by exact_mod_cast hu
  refine (mul_le_mul_of_nonneg_right hu' (by positivity :
    0 ≤ (trapCount (Fintype.card C) m t : ℝ) *
      (ρ * 2 ^ Fintype.card C) ^ (Fintype.card R - B.card))).trans ?_
  rw [hb, mul_pow]
  have he : ((2 : ℝ) ^ Fintype.card C) ^ Fintype.card R =
      ((2 : ℝ) ^ Fintype.card C) ^ Fintype.card C *
      ((2 : ℝ) ^ Fintype.card C) ^ (Fintype.card R - Fintype.card C) := by
    rw [← pow_add, Nat.add_sub_of_le hc]
  rw [he]
  exact le_of_eq (by ring)

def tables (R C : Type*) [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (L : ℕ) : Finset (R → Row C) := univ.filter (fun T => bad T L)

/-- Uniform for all numbers of columns strictly below the number of rows. -/
theorem tables_bound (hρ : 0 < ρ) (hm : SmallChance ρ m) (hp : (3/4 : ℝ)^t ≤ ρ)
    (hc : Fintype.card C < Fintype.card R) :
    ((tables R C (threshold m t)).card : ℝ) ≤ (2 : ℝ) ^ Fintype.card R *
      ((trapCount (Fintype.card C) m t : ℝ) * ρ ^ (Fintype.card R - Fintype.card C) *
        ((2 : ℝ) ^ Fintype.card C) ^ Fintype.card R) := by
  let S := (univ : Finset R).powersetCard (Fintype.card C)
  let A := fun B : Finset R => window C B m t ρ
  have hs : S.card ≤ 2 ^ Fintype.card R := by
    rw [← card_univ (α := R), ← card_powerset]
    exact card_le_card fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have he : tables R C (threshold m t) ⊆ S.biUnion A := by
    intro T ht
    have hu := (mem_filter.mp ht).2
    obtain ⟨B, hb, hv⟩ := hu.1.minor hc.le
    obtain ⟨H, hh, hg⟩ := trap_exists hc hu hv hm hp
    exact mem_biUnion.mpr ⟨B, hb, mem_biUnion.mpr ⟨restrict T B,
      mem_filter.mpr ⟨mem_univ _, hv⟩, mem_biUnion.mpr
      ⟨H, hh, mem_filter.mpr ⟨mem_univ _, rfl, fun i _ => hg i⟩⟩⟩⟩
  have hs' : (S.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card R := by exact_mod_cast hs
  refine (Nat.cast_le.mpr (card_le_card he)).trans ?_
  refine le_trans (union_bound ?_) (mul_le_mul_of_nonneg_right hs' (by positivity))
  exact fun B hb => window_bound hρ (mem_powersetCard.mp hb).2 hc.le m t

end
end Cube.Table
