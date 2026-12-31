module

public import Nilsson.MomentEuler
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted divisor sum for Proposition tail

An explicit bound for all integer cutoffs. The 1/10 moment of the
largest powerful divisor is kept, so that one can discard a large
powerful part after this estimate.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

private theorem fourth (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/4 : ℝ))^4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- A discrete comparison with the increment of the fourth root. -/
theorem step (n : ℕ) :
    ((n+1 : ℕ) : ℝ)^(-3/4 : ℝ) ≤
      4 * (((n+1 : ℕ) : ℝ)^(1/4 : ℝ) - (n : ℝ)^(1/4 : ℝ)) := by
  let a := ((n+1 : ℕ) : ℝ)^(1/4 : ℝ)
  let b := (n : ℝ)^(1/4 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : b ≤ a := Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast n.le_succ) (by norm_num)
  have h₁ : a^4 - b^4 = 1 := by
    rw [show a^4 = ((n+1 : ℕ) : ℝ) from fourth _ (by positivity),
      show b^4 = (n : ℝ) from fourth _ (by positivity)]
    simp
  have h₂ : a^3 + a^2*b + a*b^2 + b^3 ≤ 4*a^3 := by
    have q₁ := mul_le_mul_of_nonneg_left hab (sq_nonneg a)
    have q₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab 2) ha.le
    have q₃ := pow_le_pow_left₀ hb hab 3
    linarith only [q₁,q₂,q₃]
  have h₃ : ((n+1 : ℕ) : ℝ)^(-3/4 : ℝ) * a^3 = 1 := by
    unfold a
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
    norm_num
  apply (mul_le_mul_iff_left₀ (pow_pos ha 3)).mp
  rw [h₃]
  change 1 ≤ 4 * (a-b) * a^3
  rw [← h₁]
  calc
    _ = (a-b) * (a^3 + a^2*b + a*b^2 + b^3) := by ring
    _ ≤ (a-b) * (4*a^3) := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hab)
    _ = 4*(a-b)*a^3 := by ring

theorem quarter_sum (N : ℕ) :
    (∑ i ∈ Icc 1 N, (i : ℝ)^(-3/4 : ℝ)) ≤ 4 * (N : ℝ)^(1/4 : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [he, sum_insert (by simp)]
    linarith only [ih, step n]

private theorem separate (N : ℕ) :
    (∑ n ∈ Icc 1 N, weight n) ≤
      ∑ m ∈ powerfulUpTo N, ∑ j ∈ Icc 1 (N / m),
        coeff m * (m : ℝ)^(1/4 : ℝ) * (j : ℝ)^(-3/4 : ℝ) := by
  let enc : ℕ → Σ _ : ℕ, ℕ := fun n => ⟨r n, s n⟩
  have inj : Set.InjOn enc (Icc 1 N) := by
    intro m hm n hn he
    have hl := (mem_Icc.mp hm).1
    have hk := (mem_Icc.mp hn).1
    exact (decompose (by omega : m ≠ 0)).symm.trans
      ((congrArg (fun x : Σ _ : ℕ, ℕ => x.1 * x.2) he).trans (decompose (by omega)))
  rw [sum_sigma' (σ := fun _ => ℕ) _ (fun m => Icc 1 (N / m))]
  apply sum_le_sum_of_injOn enc inj
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have hn' : n ≠ 0 := by omega
    have hr : r n ≤ N := (Nat.le_mul_of_pos_right _ (s_pos hn')).trans
      ((decompose hn').le.trans hu)
    have hs : s n ≤ N / r n :=
      (Nat.le_div_iff_mul_le (r_pos hn')).mpr (by rw [mul_comm, decompose hn']; exact hu)
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨r_pos hn',hr⟩, r_powerful _⟩,
      mem_Icc.mpr ⟨s_pos hn',hs⟩⟩
  · intro n hn
    exact le_of_eq (weight_factor (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1))
  · intro x _ _
    exact mul_nonneg (mul_nonneg (coeff_nonneg _) (by positivity)) (by positivity)


theorem weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  mul_nonneg (mul_nonneg (by positivity) (nu_nonneg _)) (by positivity)

/-- The weighted sum in Proposition tail, including an explicit absolute constant. -/
theorem weighted_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, weight n) ≤ 4 * eulerBound * (N : ℝ)^(1/4 : ℝ) := by
  refine (separate N).trans ?_
  calc
    _ ≤ ∑ m ∈ powerfulUpTo N, 4 * coeff m * (N : ℝ)^(1/4 : ℝ) := by
      apply sum_le_sum
      intro m _
      rw [← mul_sum]
      have h := coeff_nonneg m
      refine le_trans (mul_le_mul_of_nonneg_left (quarter_sum (N / m)) (by positivity)) ?_
      have he : (m : ℝ)^(1/4 : ℝ) * ((N / m : ℕ) : ℝ)^(1/4 : ℝ) ≤
          (N : ℝ)^(1/4 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul]
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        exact_mod_cast Nat.mul_div_le N m
      linarith only [mul_le_mul_of_nonneg_left he h]
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (powerful_sum N) (by norm_num)) (by positivity)

theorem weighted_sum_real {L : ℝ} (h : 0 ≤ L) :
    (∑ n ∈ Icc 1 ⌊L⌋₊, weight n) ≤ 4 * eulerBound * L^(1/4 : ℝ) :=
  (weighted_sum _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le h) (by norm_num))
    (mul_nonneg (by norm_num) euler_pos.le))

end Nilsson.Moment
end
