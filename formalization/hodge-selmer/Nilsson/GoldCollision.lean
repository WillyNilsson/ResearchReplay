module

public import Nilsson.GoldBudget
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted collision argument for the tower step

The finite part of the proof of Lemma towerstep and the vertical pairing
in §10.4. The outside data can include a reference draw. Each outside
outcome has its own finite set of possible values of the matching variable.
This set is fixed before sampling the k-set J. Its size, the size of the
window, and every zero set can depend on the outside data.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld
open Finset

variable {Ω I : Type*} {U : Ω → Type*} [DecidableEq I]

/-- The factor in eq:toweromega, relative to uniform sampling from the
whole window. Division by zero in ℝ gives the specified zero value. -/
def weight (k : ℕ) (s z J : Finset I) : ℝ :=
  if J ⊆ z then (s.card.choose k : ℝ) / z.card.choose k else 0

theorem weight_nonneg (k : ℕ) (s z J : Finset I) : 0 ≤ weight k s z J := by
  unfold weight
  split <;> positivity

/-- Exact normalization, including the case where too few zeros remain. -/
theorem weight_average {s z : Finset I} (hz : z ⊆ s) (k : ℕ) :
    (∑ J ∈ s.powersetCard k, (s.card.choose k : ℝ)⁻¹ * weight k s z J) =
      if k ≤ z.card then 1 else 0 := by
  have he : (s.powersetCard k).filter (· ⊆ z) = z.powersetCard k := by
    ext J
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hz, h.2⟩, h.1⟩⟩
  simp only [weight, mul_ite, mul_zero, ← sum_filter, he, sum_const, card_powersetCard,
    nsmul_eq_mul]
  split
  · next hk =>
      have hs : (s.card.choose k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (hk.trans (card_le_card hz))).ne'
      have ht : (z.card.choose k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hk).ne'
      field_simp
  · next hk =>
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero, zero_mul]

/-- An outside law and the zero sets of every possible match. -/
structure Window (I : Type*) (U : Ω → Type*) where
  μ : Ω → ℝ
  nonneg : ∀ o, 0 ≤ μ o
  slots : Ω → Finset I
  zeros : ∀ o, U o → Finset I
  subset : ∀ o u, zeros o u ⊆ slots o

namespace Window
variable (W : Window I U) (k : ℕ)

def coeff (o : Ω) (u : U o) (J : Finset I) : ℝ :=
  W.μ o * ((W.slots o).card.choose k : ℝ)⁻¹ *
    weight k (W.slots o) (W.zeros o u) J

theorem coeff_nonneg (o : Ω) (u : U o) (J : Finset I) : 0 ≤ W.coeff k o u J := by
  exact mul_nonneg (mul_nonneg (W.nonneg o) (by positivity)) (weight_nonneg ..)

variable [Fintype Ω] [∀ o, Fintype (U o)]

def mass (p : ∀ o, U o → Finset I → ℝ) :=
  ∑ o, ∑ u, ∑ J ∈ (W.slots o).powersetCard k, W.coeff k o u J * p o u J

def raw (p : ∀ o, U o → Finset I → ℝ) :=
  ∑ o, ∑ u, ∑ J ∈ (W.slots o).powersetCard k,
    W.μ o * ((W.slots o).card.choose k : ℝ)⁻¹ * p o u J

/-- Eq:towerbudget, with explicit bound independent of k. Additional
zero-probability indices in U only enlarge the left side. -/
theorem budget : W.mass k (fun _ _ _ => 1) ≤ ∑ o, W.μ o * Nat.card (U o) := by
  unfold mass
  apply sum_le_sum
  intro o _
  calc
    _ ≤ ∑ _u : U o, W.μ o := by
      apply sum_le_sum
      intro u _
      simp only [coeff, mul_one, mul_assoc, ← mul_sum, weight_average (W.subset o u)]
      split
      · exact le_of_eq (mul_one _)
      · rw [mul_zero]
        exact W.nonneg o
    _ = _ := by simp [Nat.card_eq_fintype_card, mul_comm]

/-- Cauchy–Schwarz across the outside law, the matching values and J. -/
theorem cauchy (p : ∀ o, U o → Finset I → ℝ) :
    W.mass k p ^ 2 ≤ W.mass k (fun _ _ _ => 1) * W.mass k (fun o u J => p o u J ^ 2) := by
  unfold mass
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun o _ => sum_nonneg fun u _ => sum_nonneg fun J _ =>
      mul_nonneg (W.coeff_nonneg k o u J) zero_le_one
  · exact fun o _ => sum_nonneg fun u _ => sum_nonneg fun J _ =>
      mul_nonneg (W.coeff_nonneg k o u J) (sq_nonneg _)
  intro o _
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun u _ => sum_nonneg fun J _ => mul_nonneg (W.coeff_nonneg k o u J) zero_le_one
  · exact fun u _ => sum_nonneg fun J _ => mul_nonneg (W.coeff_nonneg k o u J) (sq_nonneg _)
  intro u _
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun J _ => mul_nonneg (W.coeff_nonneg k o u J) zero_le_one
  · exact fun J _ => mul_nonneg (W.coeff_nonneg k o u J) (sq_nonneg _)
  intro J _
  exact le_of_eq (by ring)


theorem matched_mass (p : ∀ o, U o → Finset I → ℝ) :
    W.mass k p ^ 2 ≤ (∑ o, W.μ o * Nat.card (U o)) *
      W.mass k (fun o u J => p o u J ^ 2) := by
  refine (W.cauchy k p).trans (mul_le_mul_of_nonneg_right (W.budget k) ?_)
  exact sum_nonneg fun o _ => sum_nonneg fun u _ => sum_nonneg fun J _ =>
    mul_nonneg (W.coeff_nonneg k o u J) (sq_nonneg _)

/-- Removing a bounded weight costs only the success bound D. No bound
on weights of unsuccessful samples is needed. -/
theorem remove_weight (q : ∀ o, U o → Finset I → ℝ) {D : ℝ}
    (hq : ∀ o u J, 0 ≤ q o u J)
    (hd : ∀ o u J, 0 < q o u J → weight k (W.slots o) (W.zeros o u) J ≤ D) :
    W.mass k q ≤ D * W.raw k q := by
  unfold mass raw
  simp only [mul_sum]
  apply sum_le_sum
  intro o _
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro J _
  rcases (hq o u J).eq_or_lt with h | h
  · simp [← h]
  · have hm := mul_le_mul_of_nonneg_left (hd o u J h)
      (mul_nonneg (W.nonneg o)
        (show 0 ≤ ((W.slots o).card.choose k : ℝ)⁻¹ by positivity))
    refine (mul_le_mul_of_nonneg_right hm h.le).trans_eq ?_
    ring

/-- Finite weighted collision theorem. Here p is the conditional mass of
one successful draw with specified match and q that of an accepted
matched pair. The failure bound can absorb the toggles, diagonal and
sampling errors. B need only bound the mean size of the reference set. -/
theorem collision (p q : ∀ o, U o → Finset I → ℝ) {B D c ε : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hc : 0 ≤ c)
    (hb : (∑ o, W.μ o * Nat.card (U o)) ≤ B)
    (hp : c ≤ W.mass k p) (hq : ∀ o u J, 0 ≤ q o u J)
    (hd : ∀ o u J, 0 < q o u J → weight k (W.slots o) (W.zeros o u) J ≤ D)
    (hfail : W.mass k (fun o u J => p o u J ^ 2 - q o u J) ≤ ε) :
    (c^2 / B - ε) / D ≤ W.raw k q := by
  have he : W.mass k (fun o u J => p o u J ^ 2 - q o u J) =
      W.mass k (fun o u J => p o u J ^ 2) - W.mass k q := by
    simp only [mass, mul_sub, sum_sub_distrib]
  rw [he] at hfail
  have hp2 : 0 ≤ W.mass k (fun o u J => p o u J ^ 2) :=
    sum_nonneg fun o _ => sum_nonneg fun u _ => sum_nonneg fun J _ =>
      mul_nonneg (W.coeff_nonneg k o u J) (sq_nonneg _)
  have hlo : c^2 / B ≤ W.mass k (fun o u J => p o u J ^ 2) := by
    rw [div_le_iff₀ hB, mul_comm]
    exact (pow_le_pow_left₀ hc hp 2).trans
      ((W.matched_mass k p).trans (mul_le_mul_of_nonneg_right hb hp2))
  rw [div_le_iff₀ hD, mul_comm]
  exact (sub_le_iff_le_add.mpr
    (hlo.trans (sub_le_iff_le_add'.mp hfail))).trans
    (W.remove_weight k q hq hd)

end Window


namespace Reference
variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
variable {Γ G : Type*} [Mul Γ] [Fintype G]
variable [Fintype Ω] [∀ o, Fintype (U o)]

/-- Applying the common reference budget to the vertical match over
arbitrary outside data. Each candidate set can be any subfamily of the
possible vertical matching data, selected before J. -/
theorem vertical_collision (W : Window I U) (k : ℕ) (R : Ω → Reference O Γ G)
    [∀ o, Finite (R o).space] (hρ : Residue ρ)
    (encode : ∀ o, U o ↪ ↥((R o).matchSet hρ))
    (p q : ∀ o, U o → Finset I → ℝ) {B D c ε : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hc : 0 ≤ c)
    (hb : (∑ o, W.μ o * (Nat.card (R o).space : ℝ)^2) ≤ B)
    (hp : c ≤ W.mass k p) (hq : ∀ o u J, 0 ≤ q o u J)
    (hd : ∀ o u J, 0 < q o u J → weight k (W.slots o) (W.zeros o u) J ≤ D)
    (hfail : W.mass k (fun o u J => p o u J ^ 2 - q o u J) ≤ ε) :
    (c^2 / B - ε) / D ≤ W.raw k q := by
  refine W.collision k p q hB hD hc (le_trans ?_ hb) hp hq hd hfail
  apply sum_le_sum
  intro o _
  apply mul_le_mul_of_nonneg_left _ (W.nonneg o)
  obtain ⟨hfin, bound⟩ := (R o).budget hρ
  exact_mod_cast (Nat.card_le_card_of_injective (encode o) (encode o).injective).trans bound

end Reference
end Nilsson.Goldfeld
end

