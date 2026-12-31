module

public import Nilsson.RankMomentPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite alternating comparison. Two nonnegative laws with matching
frame moments through d have maximal-rank masses close to each other.
The comparison retains explicit errors on all these moments. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Sieve
open Finset AllRanks Frames
open scoped Classical

variable (q : ℕ) {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

def head (z : Ω → ℕ) (w : Ω → ℝ) := mass w (fun a => z a = 0)

def sumCut (z : Ω → ℕ) (w : Ω → ℝ) (d : ℕ) := ∑ a, w a * cutoff q (z a) d

def cost (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | d+1 => r (d+1) + ((q:ℝ)^(d+1) - 1) * cost r d

variable (z : Ω → ℕ) (w : Ω → ℝ)

theorem cut_step (hq : 2 ≤ q) (d : ℕ) :
    sumCut q z w (d+1) = moment q z w (d+1) - ((q:ℝ)^(d+1) - 1) * sumCut q z w d := by
  unfold sumCut moment
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by rw [cutoff_step q hq]; ring

theorem cut_remainder (hq : 2 ≤ q) (hw : ∀ a, 0 ≤ w a) (d : ℕ) :
    let e := (sumCut q z w d - (-1:ℝ)^d * scale q d * head z w) * ((q:ℝ)^(d+1) - 1)
    0 ≤ e ∧ e ≤ moment q z w (d+1) := by
  dsimp only [sumCut, head, mass, moment]
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  have he (a : Ω) :
      (w a * cutoff q (z a) d - (-1)^d * scale q d * (if z a = 0 then w a else 0)) *
        ((q:ℝ)^(d+1) - 1) =
      w a * ((cutoff q (z a) d - if z a = 0 then (-1:ℝ)^d * scale q d else 0) *
        ((q:ℝ)^(d+1) - 1)) := by
    split <;> ring
  constructor
  · apply sum_nonneg
    intro a _
    have hh := mul_nonneg (hw a) (cutoff_bound q hq (z a) d).1
    rw [← he] at hh
    by_cases hz : z a = 0 <;> simpa only [hz,ite_true,ite_false] using hh
  apply sum_le_sum
  intro a _
  have hh := mul_le_mul_of_nonneg_left (cutoff_bound q hq (z a) d).2 (hw a)
  rw [← he] at hh
  by_cases hz : z a = 0 <;> simpa only [hz,ite_true,ite_false] using hh

variable (z' : Ω' → ℕ) (w' : Ω' → ℝ) (r : ℕ → ℝ)

theorem cut_distance (hq : 2 ≤ q) (ht : ∑ a, w a = ∑ a, w' a) (d : ℕ)
    (h : ∀ j ≤ d, |moment q z w j - moment q z' w' j| ≤ r j) :
    |sumCut q z w d - sumCut q z' w' d| ≤ cost q r d := by
  induction d with
  | zero => simp [sumCut,cutoff,cost,ht]
  | succ d ih =>
    rw [cut_step q z w hq,cut_step q z' w' hq,cost,sub_sub_sub_comm,← mul_sub]
    refine (abs_sub _ _).trans (add_le_add (h _ le_rfl) ?_)
    have hp : 0 ≤ (q:ℝ)^(d+1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by
      exact_mod_cast (show 1 ≤ q by omega)))
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (ih (fun j hj => h j (by omega))) hp

theorem compare (hq : 2 ≤ q) (hw : ∀ a, 0 ≤ w a) (hw' : ∀ a, 0 ≤ w' a)
    (ht : ∑ a, w a = ∑ a, w' a) (d : ℕ)
    (h : ∀ j ≤ d+1, |moment q z w j - moment q z' w' j| ≤ r j) :
    |head z w - head z' w'| * scale q (d+1) ≤ moment q z' w' (d+1) + cost q r (d+1) := by
  have ha := cut_remainder q z w hq hw d
  have hb := cut_remainder q z' w' hq hw' d
  have hc := cut_distance q z w z' w' r hq ht d (fun j hj => h j (by omega))
  have hd := abs_le.mp (h _ le_rfl)
  let p := (q:ℝ)^(d+1) - 1
  have hp : 0 ≤ p := sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega)))
  have he : |(sumCut q z w d - sumCut q z' w' d) * p| ≤ p * cost q r d := by
    rw [mul_comm,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hc hp
  have hg : scale q (d+1) = scale q d * p := prod_range_succ _ _
  have hs : |head z w - head z' w'| * scale q (d+1) =
      |(-1:ℝ)^d * scale q d * (head z w - head z' w') * p| := by
    rw [hg,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (scale_pos q hq d).le,abs_of_nonneg hp]
    ring
  rw [hs,cost]
  dsimp only [p] at *
  apply abs_le.mpr
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,(abs_le.mp he).1,(abs_le.mp he).2,hd.1,hd.2]

end Nilsson.Sampling.Sieve
end
