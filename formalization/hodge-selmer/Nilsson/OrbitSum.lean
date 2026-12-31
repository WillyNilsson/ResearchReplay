module

public import Nilsson.OrbitCover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Summing a uniform estimate of the shape in eq:rankonecount after
absorbing the fixed comparison between Q and the height scale. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Matrix Module Finset
open scoped Classical

variable {P J : Type*} [Fintype P]
  {k ι : P → Type*} [∀ p, Field (k p)] [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  [∀ p, Finite (k p)]
  (odd : ∀ p, (2 : k p) ≠ 0) (three : ∀ p, (3 : k p) ≠ 0)
  (size : ∀ p, Fintype.card (ι p) = 4)

include three in
theorem shortMass_pos : 0 < Bit.shortMass k := by
  rw [Bit.short_product]
  exact prod_pos fun p _ => Bit.rho_pos (three p)

variable [Fintype J] {O : J → Type*}
  (A : ∀ _j : J, ∀ p : P, Matrix (ι p) (ι p) (k p))
  (D : ∀ j, O j → ∀ p : P, Matrix (ι p) (ι p) (k p))
  (sym : ∀ j p, (A j p).IsSymm) (nz : ∀ j p, (A j p).det ≠ 0)
  (sq : ∀ j p, IsSquare (A j p).det)
  (H L C δ : ℚ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
  (leading : (Fintype.card J : ℚ) ≤ L*H)
  (orbit : ∀ j, (Nat.card {o // Passes A D j o} : ℚ) ≤
    H^4 * (C * Bit.matrixMass (A j) + δ))

include odd three size sym nz sq hC hδ leading orbit

theorem orbit_sum :
    (∑ j, (Nat.card {o // Passes A D j o} : ℚ)) ≤
      H^5 * (L*C*(1/2)^Fintype.card P * Bit.shortMass k + L*δ) := by
  have hρ := shortMass_pos three
  let T := H^4 * (C * ((1/2)^Fintype.card P * Bit.shortMass k) + δ)
  have ht : 0 ≤ T := by unfold T; positivity
  calc
    _ ≤ ∑ _j : J, T := by
      apply sum_le_sum
      intro j _
      have h := (div_le_iff₀ hρ).mp
        (Bit.product_bound odd three (A j) size (sym j) (nz j) (sq j))
      exact (orbit j).trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h hC) (le_refl δ)) (by positivity))
    _ = (Fintype.card J : ℚ) * T := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ L*H*T := mul_le_mul_of_nonneg_right leading ht
    _ = _ := by unfold T; ring

end Nilsson.ShaBase
end
