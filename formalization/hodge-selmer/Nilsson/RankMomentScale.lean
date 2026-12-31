module

public import Nilsson.RankMomentPolynomial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! Explicit decay of the interpolation remainder, independent of the ambient dimensions. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Sieve
open Finset AllRanks

theorem gl_scale (q : ℕ) (hq : 2 ≤ q) (d : ℕ) :
    (ways q d d : ℝ) = (q:ℝ)^(∑ i ∈ range d, i) * scale q d := by
  rw [ways_real q hq,scale,← prod_range_reflect (fun i => (q:ℝ)^(i+1)-1),
    ← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [mul_sub,mul_one,← pow_add]
  have := mem_range.mp hi
  rw [show i + (d-1-i+1) = d by omega]

theorem triangle (d : ℕ) : (∑ i ∈ range d, i) + d*(d+1)/2 = d*d := by
  have hh := sum_range_id_mul_two (d+1)
  rw [sum_range_succ,Nat.add_sub_cancel,mul_comm (d+1) d] at hh
  have he := sum_range_id_mul_two d
  rw [Nat.mul_sub_left_distrib,Nat.mul_one] at he
  rw [Nat.mul_add,Nat.mul_one] at hh ⊢
  omega

theorem scale_lower (q : ℕ) (hq : 2 ≤ q) (d : ℕ) :
    (q:ℝ)^(d*(d+1)/2) ≤ 4 * scale q d := by
  have h : (q:ℝ)^(d*d) ≤ 4 * ways q d d := by exact_mod_cast ways_lower hq d
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [gl_scale q hq,← triangle d,pow_add,mul_left_comm 4] at h
  exact le_of_mul_le_mul_left h (by positivity)

end Nilsson.Sampling.Sieve
end
