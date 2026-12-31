module

public import Nilsson.ShortRatio
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The exact ratio for a finite list of local additive counts.
The residue fields and first forms may vary with the place. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Matrix
open scoped Classical

variable {P : Type*} [Fintype P]
  {k ι : P → Type*} [∀ p, Field (k p)] [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]

def shortMass (k : P → Type*) [∀ p, Field (k p)] : ℚ :=
  (Nat.card (∀ p, GoodShort (k p)) : ℚ) / (Nat.card (∀ p, k p × k p) : ℚ)

def matrixMass (A : ∀ p, Matrix (ι p) (ι p) (k p)) : ℚ :=
  (Nat.card (∀ p, {D // matrixTest (A p) D}) : ℚ) /
  (Nat.card (∀ p, {D : Matrix (ι p) (ι p) (k p) // D.IsSymm}) : ℚ)

theorem short_product (k : P → Type*) [∀ p, Field (k p)] :
    shortMass k = ∏ p, rho (k p) := by
  simp only [shortMass,rho,Nat.card_pi,Nat.cast_prod,Finset.prod_div_distrib]

theorem matrix_product (A : ∀ p, Matrix (ι p) (ι p) (k p)) :
    matrixMass A = ∏ p, tau (A p) := by
  simp only [matrixMass,tau,Nat.card_pi,Nat.cast_prod,Finset.prod_div_distrib]

variable [∀ p, Finite (k p)] (odd : ∀ p, (2 : k p) ≠ 0) (three : ∀ p, (3 : k p) ≠ 0)
    (A : ∀ p, Matrix (ι p) (ι p) (k p))
    (size : ∀ p, Fintype.card (ι p) = 4) (sym : ∀ p, (A p).IsSymm)
    (nz : ∀ p, (A p).det ≠ 0) (sq : ∀ p, IsSquare (A p).det)
include odd three size sym nz sq

theorem product_ratio :
    matrixMass A / shortMass k = ∏ p, ((1 - (Nat.card (k p) : ℚ)⁻¹ ^ 2)^2 / 2) := by
  rw [matrix_product,short_product,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun p _ =>
    exact_ratio (odd p) (three p) (A p) (size p) (sym p) (nz p) (sq p)

theorem product_bound : matrixMass A / shortMass k ≤ (1/2 : ℚ)^Fintype.card P := by
  rw [matrix_product,short_product,← Finset.prod_div_distrib]
  calc
    _ ≤ ∏ _p : P, (1/2 : ℚ) := by
      exact Finset.prod_le_prod₀ (fun p _ => div_nonneg
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (rho_pos (three p)).le)
        fun p _ => ratio_le (odd p) (three p) (A p) (size p) (sym p) (nz p) (sq p)
    _ = _ := by rw [Finset.prod_const,Finset.card_univ]

end Nilsson.Bit
end
