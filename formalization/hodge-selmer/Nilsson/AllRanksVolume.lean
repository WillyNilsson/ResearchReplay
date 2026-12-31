module

public import Nilsson.AllRanksExact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A uniform lower bound for the full linear group

At least a quarter of all d by d matrices are invertible, uniformly
in d and q ≥ 2. Bound the total loss before the last column by one
half, then use the other half for the final column. Everything is
proved over the natural numbers.
-/

@[expose] public section
namespace Nilsson.AllRanks
open Finset

theorem ways_range (q n d : ℕ) :
    ways q n d = ∏ i ∈ range d, (q^n - q^i) :=
  Fin.prod_univ_eq_prod_range (fun i => q^n - q^i) d

private theorem prefix_upper (t q d : ℕ) :
    (∏ i ∈ range d, (t - q^i)) ≤ t^d := by
  calc
    _ ≤ ∏ _i ∈ range d, t :=
      prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
    _ = _ := by rw [prod_const,card_range]

theorem ways_upper (q n d : ℕ) : ways q n d ≤ q^(n*d) := by
  rw [ways_range,pow_mul]
  exact prefix_upper _ _ _

private theorem prefix_loss (t q d : ℕ) (h : ∀ i < d, q^i ≤ t) :
    t^d * t ≤ t * (∏ i ∈ range d, (t-q^i)) + (∑ i ∈ range d, q^i) * t^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let P := ∏ i ∈ range d, (t-q^i)
    let S := ∑ i ∈ range d, q^i
    have hu := h d (Nat.lt_succ_self _)
    have hl := ih fun i hi => h i (by omega)
    rw [prod_range_succ,sum_range_succ]
    calc
      _ = t^d*t*t := by rw [pow_succ]
      _ ≤ (t*P+S*t^d)*t := Nat.mul_le_mul_right _ hl
      _ = t*(P*(t-q^d)) + S*t^(d+1) + P*t*q^d := by
        have he : t*(P*t) = t*(P*(t-q^d)) + P*t*q^d := by
          calc
            _ = t*(P*((t-q^d)+q^d)) := by rw [Nat.sub_add_cancel hu]
            _ = _ := by ring
        rw [show (t*P+S*t^d)*t = t*(P*t)+S*t^(d+1) by ring,he]
        ring
      _ ≤ t*(P*(t-q^d)) + S*t^(d+1) + t^d*t*q^d :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (prefix_upper t q d))) _
      _ = t*(P*(t-q^d)) + (S+q^d)*t^(d+1) := by ring

private theorem sum_bound {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    (∑ i ∈ range d, q^i) ≤ q^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,pow_succ]
    exact (Nat.add_le_add_right ih _).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hq)

theorem ways_lower {q : ℕ} (hq : 2 ≤ q) (d : ℕ) : q^(d*d) ≤ 4 * ways q d d := by
  cases d with
  | zero => simp [ways]
  | succ d =>
    let t := q^(d+1)
    let P := ∏ i ∈ range d, (t-q^i)
    let S := ∑ i ∈ range d, q^i
    have ht : 0 < t := pow_pos (by omega) _
    have hq' : 2*q^d ≤ t := by
      unfold t
      rw [pow_succ,mul_comm 2]
      exact Nat.mul_le_mul_left _ hq
    have hS : 2*S ≤ t := (Nat.mul_le_mul_left 2 (sum_bound hq d)).trans hq'
    have h₁ : t^d*t ≤ t*P+S*t^d :=
      prefix_loss t q d (fun i hi => Nat.pow_le_pow_right (by omega) (by omega : i ≤ d+1))
    have h₂ : 2*(S*t^d) ≤ t^d*t := by
      rw [← mul_assoc,mul_comm (t^d)]
      exact Nat.mul_le_mul_right _ hS
    have h₃ : t^d ≤ 2*P := by
      apply Nat.le_of_mul_le_mul_left _ ht
      rw [show t*(2*P) = 2*(t*P) by ring,mul_comm t (t^d)]
      omega
    rw [ways_range,prod_range_succ,pow_mul]
    change t^(d+1) ≤ 4*(P*(t-q^d))
    rw [pow_succ]
    exact (Nat.mul_le_mul h₃ (by omega : t ≤ 2*(t-q^d))).trans (le_of_eq (by ring))

end Nilsson.AllRanks
