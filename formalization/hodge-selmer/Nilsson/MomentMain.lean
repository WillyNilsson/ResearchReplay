module

public import Nilsson.MomentRegular
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Conditional second-moment power saving for the multiplicative tail

Parameters in the manuscript are δ = 10⁶ η and δ' = 1000 η.
The inputs below isolate the orbit comparisons and small-group
arithmetic count. The summation, the lattice estimates in the deep
cusp, and all losses in the exponents are explicit.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

variable {X C A B η : ℝ} {E : Type*} [Fintype E] {K L V : E → Type*}
  [∀ e, AddCommGroup (K e)] [∀ e, AddCommGroup (L e)] [∀ e, AddCommGroup (V e)]
  [∀ e, Module (ZMod 2) (K e)] [∀ e, Module (ZMod 2) (L e)] [∀ e, Module (ZMod 2) (V e)]
  [∀ e, Finite (K e)] [∀ e, Finite (L e)]

def tailConstant (C A B η : ℝ) :=
  32 * (B * savingConstant C η + 2*C*regularConstant C A η)

/-- Large Selmer groups at one height X. No estimate for the total population
of pairs, nor any cardinality bound for the cusp boxes, is assumed. -/
theorem large_tail (hX : 1 ≤ X) (hc : 1 ≤ C) (hη : 0 < η) (hC : 6*C < X^η)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (φ : ∀ e, K e →ₗ[ZMod 2] L e)
    (ι : ∀ e, K e →ₗ[ZMod 2] V e) (hi : ∀ e, Function.Injective (ι e))
    (S : ∀ e, Finset (V e)) (hs : ∀ e, Nat.card (K e) ≤ 2 * (S e).card)
    (hK : ∀ e, 8 ≤ Nat.card (K e)) (hL : ∀ e, Nat.card (L e) ≤ 4)
    (j n : Samples φ ι S → ℕ) (hn : ∀ x, 0 < n x ∧ (n x : ℝ) ≤ C*X)
    (hW : ExceptionalOrbits X B η j n) (hR : RegularOrbits X C A η j n) :
    (∑ e, (Nat.card (K e) : ℝ)^2) ≤ tailConstant C A B η * X^(5-η/20) := by
  have hh := regularConstant_nonneg hc hA hη
  have hpos : 0 < C := zero_lt_one.trans_le hc
  have h₁ := second_moment_reduction hX hc hB hη φ ι hi S hs hK hL j n hn hW
  have h₂ := (hR.bound hX hc hη hC hA hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX (by linarith : 5-η ≤ 5-η/20)) (by positivity))
  unfold tailConstant
  linarith only [h₁,h₂]

/-- Add an independently counted small-group range. Its only inputs are a
bound of seven on each size and a power-saving bound on the number of curves. -/
theorem weighted_tail (hX : 1 ≤ X) (hc : 1 ≤ C) (hη : 0 < η) (hC : 6*C < X^η)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (φ : ∀ e, K e →ₗ[ZMod 2] L e)
    (ι : ∀ e, K e →ₗ[ZMod 2] V e) (hi : ∀ e, Function.Injective (ι e))
    (S : ∀ e, Finset (V e)) (hs : ∀ e, Nat.card (K e) ≤ 2 * (S e).card)
    (hK : ∀ e, 8 ≤ Nat.card (K e)) (hL : ∀ e, Nat.card (L e) ≤ 4)
    (j n : Samples φ ι S → ℕ) (hn : ∀ x, 0 < n x ∧ (n x : ℝ) ≤ C*X)
    (hW : ExceptionalOrbits X B η j n) (hR : RegularOrbits X C A η j n)
    {Small : Type*} [Fintype Small] (k : Small → ℕ) (hk : ∀ e, k e < 8)
    {D : ℝ} (hd : (Fintype.card Small : ℝ) ≤ D * X^(5-η/20)) :
    (∑ e, (Nat.card (K e) : ℝ)^2) + (∑ e, (k e : ℝ)^2) ≤
      (tailConstant C A B η + 49*D) * X^(5-η/20) := by
  rw [add_mul]
  refine add_le_add (large_tail hX hc hη hC hA hB φ ι hi S hs hK hL j n hn hW hR) ?_
  calc
    _ ≤ ∑ _e : Small, (7 : ℝ)^2 := by
      apply sum_le_sum
      intro e _
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_of_lt_succ (hk e)) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ]
      linarith only [hd]

end Nilsson.Moment
end
