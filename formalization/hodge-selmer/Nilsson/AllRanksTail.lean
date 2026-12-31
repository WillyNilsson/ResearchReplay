module

public import Nilsson.AllRanksFrame
public import Nilsson.AllRanksVolume
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring

/-!
# Quadratic large-deficiency tail

The probability of rank ≤ min(m,n) - d, expressed without truncated
subtraction, is at most 4 q^(-d(|m-n|+d)).
-/

@[expose] public section
namespace Nilsson.AllRanks
open LinearMap Module

theorem simplify_bound {q a b m n d : ℕ} (hq : 2 ≤ q) (hmn : m ≤ n)
    (h : a * ways q d d * q^(d*n) ≤ b * ways q m d) :
    a * q^(d*((n-m)+d)) ≤ 4*b := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(m*d) from pow_pos (by omega) _)
  have he : d*((n-m)+d) + m*d = d*d + d*n := by
    calc
      _ = d*d + d*((n-m)+m) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hmn]
  calc
    _ = a * q^(d*d) * q^(d*n) := by rw [mul_assoc, ← pow_add, he, pow_add, mul_assoc]
    _ ≤ a * (4*ways q d d) * q^(d*n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ways_lower hq d))
    _ = 4 * (a * ways q d d * q^(d*n)) := by ring
    _ ≤ 4 * (b * ways q m d) := Nat.mul_le_mul_left _ h
    _ ≤ 4 * b * q^(m*d) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ways_upper q m d))

variable (k V W : Type*) [Field k] [Finite k]
  [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W] [Finite W]

theorem tail (d : ℕ) :
    Nat.card {f : V →ₗ[k] W // finrank k (range f) + d ≤
      min (finrank k V) (finrank k W)} *
      Nat.card k ^ (d * (Nat.dist (finrank k V) (finrank k W) + d)) ≤
      4 * Nat.card (V →ₗ[k] W) := by
  rw [Nat.dist_eq_max_sub_min]
  exact simplify_bound Finite.one_lt_card min_le_max (frame_bound k V W d)

end Nilsson.AllRanks
