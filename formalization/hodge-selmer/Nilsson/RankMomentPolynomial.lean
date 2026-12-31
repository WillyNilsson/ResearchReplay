module

public import Nilsson.RankMomentFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite alternating sieve for the event of zero deficiency.
The j-th term involves only the j-frame moment. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Sieve
open Finset AllRanks Frames
open scoped Classical

variable (q : ℕ)

/-- Scaled polynomial vanishing at every positive deficiency through d. -/
def cutoff (z d : ℕ) : ℝ := ∏ i ∈ range d, ((q:ℝ)^z - q^(i+1))

def scale (d : ℕ) : ℝ := ∏ i ∈ range d, ((q:ℝ)^(i+1) - 1)

theorem scale_pos (hq : 2 ≤ q) (d : ℕ) : 0 < scale q d := by
  apply prod_pos
  intro i _
  exact sub_pos.mpr (one_lt_pow₀ (show (1:ℝ) < q by exact_mod_cast hq) (Nat.succ_ne_zero _))

theorem cutoff_zero (d : ℕ) : cutoff q 0 d = (-1:ℝ)^d * scale q d := by
  unfold cutoff scale
  rw [← card_range d,← prod_const]
  simp only [card_range]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by ring

theorem cutoff_nonnegative (hq : 2 ≤ q) {z : ℕ} (hz : 0 < z) (d : ℕ) :
    0 ≤ cutoff q z d := by
  unfold cutoff
  rcases le_or_gt z d with h|h
  · have he : z-1 ∈ range d := mem_range.mpr (by omega)
    rw [prod_eq_zero he (by rw [Nat.sub_add_cancel hz,sub_self])]
  apply prod_nonneg
  intro i hi
  exact sub_nonneg.mpr (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega))
    (show i + 1 ≤ z by have := mem_range.mp hi; omega))

theorem ways_real (hq : 2 ≤ q) (z d : ℕ) :
    (ways q z d : ℝ) = ∏ i ∈ range d, ((q:ℝ)^z - q^i) := by
  rcases lt_or_ge z d with h|h
  · rw [ways_zero h, Nat.cast_zero,prod_eq_zero (mem_range.mpr h) (sub_self _)]
  rw [ways_range,Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  have he := Nat.pow_le_pow_right (show 0 < q by omega) ((mem_range.mp hi).le.trans h)
  rw [Nat.cast_sub he,Nat.cast_pow,Nat.cast_pow]

theorem cutoff_step (hq : 2 ≤ q) (z d : ℕ) :
    cutoff q z (d+1) = ways q z (d+1) - ((q:ℝ)^(d+1) - 1) * cutoff q z d := by
  rw [ways_real q hq]
  unfold cutoff
  rw [prod_range_succ,prod_range_succ' (fun i => (q:ℝ)^z-q^i)]
  ring

theorem cutoff_bound (hq : 2 ≤ q) (z d : ℕ) :
    0 ≤ (cutoff q z d - if z = 0 then (-1:ℝ)^d * scale q d else 0) *
        ((q:ℝ)^(d+1) - 1) ∧
    (cutoff q z d - if z = 0 then (-1:ℝ)^d * scale q d else 0) *
        ((q:ℝ)^(d+1) - 1) ≤ ways q z (d+1) := by
  by_cases hz : z = 0
  · subst z
    simp [cutoff_zero]
  rw [ite_eq_right hz,sub_zero]
  refine ⟨mul_nonneg (cutoff_nonnegative q hq (Nat.pos_of_ne_zero hz) d)
    (sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega)))),?_⟩
  have h := cutoff_nonnegative q hq (Nat.pos_of_ne_zero hz) (d+1)
  rw [cutoff_step q hq] at h
  linarith

end Nilsson.Sampling.Sieve
end
