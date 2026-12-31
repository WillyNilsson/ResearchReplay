module

public import Nilsson.WallInverse
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scale the last inverse column over any characteristic-zero
coefficient field. These identities will annihilate every complementary test. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall
open Finset
variable {K : Type*} [Field K] [CharZero K]

def weight (m k r : ℕ) (V S t : K) (j : Fin (r+1)) :=
  S * (column m k r j : K) / (V * t^(k+r+j.val))

theorem column_cast (m k r : ℕ) (h : k+r ≤ m) (i : Fin (r+1)) :
    (∑ j, (m.choose (k+i.val+j.val) : K) * (column m k r j : K)) =
      if i = Fin.last r then 1 else 0 := by
  by_cases h' : i = Fin.last r <;> simpa [h'] using congrArg (Rat.cast : ℚ → K) (column_eq m k r h i)

theorem weighted (m k r : ℕ) (h : k+r ≤ m) {V S t : K} (hV : V ≠ 0) (ht : t ≠ 0)
    (i : Fin (r+1)) :
    (∑ j, weight m k r V S t j *
      ((m.choose (k+i.val+j.val) : K) * t^(k+i.val+j.val))) =
      if i = Fin.last r then S / V else 0 := by
  apply mul_left_cancel₀ (pow_ne_zero r ht)
  rw [mul_sum]
  calc
    _ = ∑ j : Fin (r+1), (S/V*t^i.val) *
        ((m.choose (k+i.val+j.val) : K) * (column m k r j : K)) := by
      apply sum_congr rfl
      intro j _
      unfold weight
      rw [pow_add,pow_add,pow_add,pow_add]
      field_simp
    _ = _ := by
      rw [← mul_sum,column_cast m k r h]
      split
      · subst i
        rw [Fin.val_last,mul_one,mul_comm]
      rw [mul_zero,mul_zero]

omit [CharZero K] in
theorem weight_last (m k r : ℕ) {V S t : K} (hV : V ≠ 0) (ht : t ≠ 0)
    (h : V * (m.choose k : K) * t^(2*(k+r)) = S * (column m k r (Fin.last r) : K)) :
    weight m k r V S t (Fin.last r) = (m.choose k : K) * t^k := by
  rw [weight,Fin.val_last,← h,div_eq_iff (mul_ne_zero hV (pow_ne_zero _ ht)),
    show 2*(k+r) = k+(k+r+r) by omega,pow_add t k]
  ring

end Nilsson.Wall
