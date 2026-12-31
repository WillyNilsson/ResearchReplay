module

public import Nilsson.MomentSignAction
public import Nilsson.MomentSignLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Local mass cancellation with prescribed sign differences

Weight each local oriented lift by the reciprocal of its stabilizer
order. The connecting image cancels exactly, giving the projective
weight times |H|/2. For any prescribed tuple of m independent signs
the total product mass is cut by the factor 2^m.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign

namespace Local
variable {I : Type*} (D : Local I) [Finite D.M]

theorem mass_factor (h : D.Admissible) :
    (Nat.card D.Classes : ℝ) * (Nat.card D.Stabilizer : ℝ)⁻¹ =
      ((Nat.card D.H : ℝ) / 2) * (Nat.card D.R.invariants : ℝ)⁻¹ := by
  have hc : 0 < (Nat.card D.connecting : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := ↥D.connecting))
  have hi : 0 < (Nat.card D.R.invariants : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := ↥D.R.invariants))
  have he : (Nat.card D.Stabilizer : ℝ) * (Nat.card D.connecting : ℝ) =
      2 * (Nat.card D.R.invariants : ℝ) := by exact_mod_cast D.stabilizer_card h
  have hs : (Nat.card D.Stabilizer : ℝ) ≠ 0 :=
    left_ne_zero_of_mul (he.trans_ne (by positivity))
  rw [← D.lift_card,Nat.cast_mul]
  field_simp
  linear_combination -(Nat.card D.Classes : ℝ) * he

end Local

/-- The oriented mass of lifts of one fixed tuple of local y's, with any
prescribed sign pattern. This theorem uses the actual cochain invariant,
connecting quotient, and fixed points of the lifted action. -/
theorem oriented_mass {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P]
    [DecidableEq I] (D : P → Local I) [∀ v, Fintype (D v).Classes] [∀ v, Finite (D v).M]
    (h : ∀ v, (D v).Admissible) (dual : ∀ v, Function.Injective (D v).pairing)
    (indep : LinearIndependent F (fun i v => (D v).χ i)) (η : I → F) :
    (∑ y : ∀ v, (D v).Classes, if (fun i => ∑ v, (D v).bit (y v) i) = η then
      (∏ v, (Nat.card (D v).Stabilizer : ℝ)⁻¹) else 0) =
      (∏ v, ((Nat.card (D v).H : ℝ) / 2) * (Nat.card (D v).R.invariants : ℝ)⁻¹) /
        2 ^ Fintype.card I := by
  rw [oriented_fair_bits D dual indep
    (fun _ => ∏ v, (Nat.card (D v).Stabilizer : ℝ)⁻¹) (by intros; rfl)]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_pi,Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [← Nat.card_eq_fintype_card]
  exact (D v).mass_factor (h v)

end Nilsson.Sign
end
