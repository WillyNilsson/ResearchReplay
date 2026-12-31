module

public import Nilsson.ShaBaseCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit proportions improving the existence deduction from the
mean. The parity distinguishes the two thresholds 4 and 8. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {V Ω : Type*} [AddCommGroup V] [Module F V] [Finite V] [Fintype Ω]

def Minimal (B : Pairing V) := finrank F (ker B) = finrank F V % 2

theorem size (B : Pairing V) : Nat.card (ker B) = 2^finrank F (ker B) := by
  rw [Module.natCard_eq_pow_finrank (K := F),
    show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]]

theorem minimal_card (B : Pairing V) (h : Minimal B) : Nat.card (ker B) ≤ 2 := by
  unfold Minimal at h
  rw [size,h]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show finrank F V % 2 ≤ 1 by omega)).trans_eq (pow_one _)

theorem minimal_threshold (B : Pairing V) (alt : Alt B) :
    let q := 2^(finrank F V % 2)
    4*q ≤ Nat.card (ker B) + if Minimal B then 3*q else 0 := by
  dsimp only
  rw [size]
  split
  next h => rw [show finrank F (ker B) = _ from h]; omega
  next h =>
    unfold Minimal at h
    have := radical_parity B alt
    rw [add_zero,← show (2:ℕ)^2 = 4 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

variable (B : Ω → Pairing V) [Nonempty Ω]

theorem strict_mean (alt : ∀ a, Alt (B a)) (h : Balanced B) :
    (∑ a, Nat.card (ker (B a))) < 3 * Fintype.card Ω := by
  let := Fintype.ofFinite V
  have he := radical_sum B alt h
  have hp := Fintype.card_pos (α := Ω)
  exact lt_of_mul_lt_mul_right (show (∑ a, Nat.card (ker (B a))) * Fintype.card V <
    3 * Fintype.card Ω * Fintype.card V by omega) (Nat.zero_le _)

theorem positive_proportion (alt : ∀ a, Alt (B a)) (h : Balanced B) :
    let q := 2^(finrank F V % 2)
    4*q*Fintype.card Ω < 3 * Fintype.card Ω + 3*q*Nat.card {a // Minimal (B a)} := by
  have he := sum_le_sum (s := univ) (fun a _ => minimal_threshold (B a) (alt a))
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    mul_comm (Fintype.card Ω),mul_comm (Finset.card _)] at he
  dsimp only
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact he.trans_lt (Nat.add_lt_add_right (strict_mean B alt h) _)

theorem even_proportion (alt : ∀ a, Alt (B a)) (h : Balanced B) (hr : finrank F V % 2 = 0) :
    Fintype.card Ω < 3 * Nat.card {a // Minimal (B a)} := by
  have hh := positive_proportion B alt h
  dsimp only at hh
  rw [hr,pow_zero] at hh
  omega

theorem odd_proportion (alt : ∀ a, Alt (B a)) (h : Balanced B) (hr : finrank F V % 2 = 1) :
    5 * Fintype.card Ω < 6 * Nat.card {a // Minimal (B a)} := by
  have hh := positive_proportion B alt h
  dsimp only at hh
  rw [hr,pow_one] at hh
  omega

theorem exists_minimal (alt : ∀ a, Alt (B a)) (h : Balanced B) :
    ∃ a, Minimal (B a) := by
  have hc : 0 < Nat.card {a // Minimal (B a)} := by
    rcases (show finrank F V % 2 = 0 ∨ finrank F V % 2 = 1 by omega) with hr|hr
    · have := even_proportion B alt h hr
      omega
    have := odd_proportion B alt h hr
    omega
  obtain ⟨a,ha⟩ := Nat.card_pos_iff.mp hc |>.1.some
  exact ⟨a,ha⟩

end Nilsson.ShaBase
end
