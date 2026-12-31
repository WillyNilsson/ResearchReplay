import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MarkovEnergy

Finite-state formalization of the summation-by-parts (energy) identity for
the transformed killed walk, and the resulting weighted input cost bound.

Setting: a finite state space `ι`, masses `m`, killing rates `k`, jump rates
`q`, conductances `c i j = m i * q i j` (symmetric, i.e. reversibility),
weights `z`, and the linear equations (with `τ = 0`)
  `(k i + ∑ j, q i j) * v i - ∑ j, q i j * z i j * v j = h i`.
Sums run over all `j`; this agrees with the manuscript's sums over `j ≠ i`
whenever there are no self-jumps (`q i i = 0`), and the identity below holds
in either case since diagonal terms appear consistently on both sides.
The quantity `Π'(1)` is the total mass `∑ i, m i * v i * h i`.
-/

namespace MarkovEnergy

variable {ι : Type*} [Fintype ι]

/-- Elementary inequality `x e^{-x} ≤ 1 - e^{-x}` (valid for all real `x`). -/
theorem mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos _
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 := mul_le_mul_of_nonneg_right h1 h2.le
  nlinarith [h4, h3]

-- Scope: the full finite summation-by-parts identity
-- Π'(1) = ∑ m k v² + ½ ∑ c (v_i - v_j)² + ∑ c (1 - z) v_i v_j,
-- derived only from the linear equations for `v` and symmetry of `c`.
theorem energy_identity (m k h v : ι → ℝ) (q c z : ι → ι → ℝ)
    (hc : ∀ i j, c i j = m i * q i j) (hsym : ∀ i j, c i j = c j i)
    (hv : ∀ i, (k i + ∑ j, q i j) * v i - ∑ j, q i j * z i j * v j = h i) :
    ∑ i, m i * v i * h i
      = ∑ i, m i * k i * v i ^ 2
        + (1/2) * ∑ i, ∑ j, c i j * (v i - v j) ^ 2
        + ∑ i, ∑ j, c i j * (1 - z i j) * v i * v j := by
  have e : ∀ i, m i * v i * h i = m i * k i * v i ^ 2 + ∑ j, c i j * v i ^ 2
      - ∑ j, c i j * z i j * v i * v j := by
    intro i
    have h2 : ∑ j, c i j * v i ^ 2 = (∑ j, q i j) * (m i * v i ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by rw [hc]; ring)
    have h3 : ∑ j, c i j * z i j * v i * v j
        = (∑ j, q i j * z i j * v j) * (m i * v i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by rw [hc]; ring)
    rw [h2, h3, ← hv i]; ring
  have hsq : ∀ i, ∑ j, c i j * (v i - v j) ^ 2
      = ∑ j, c i j * v i ^ 2 - 2 * ∑ j, c i j * v i * v j + ∑ j, c i j * v j ^ 2 := by
    intro i
    rw [show (∑ j, c i j * (v i - v j) ^ 2)
        = ∑ j, (c i j * v i ^ 2 - 2 * (c i j * v i * v j) + c i j * v j ^ 2) from
        Finset.sum_congr rfl (fun j _ => by ring)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hz : ∀ i, ∑ j, c i j * (1 - z i j) * v i * v j
      = ∑ j, c i j * v i * v j - ∑ j, c i j * z i j * v i * v j := by
    intro i
    rw [show (∑ j, c i j * (1 - z i j) * v i * v j)
        = ∑ j, (c i j * v i * v j - c i j * z i j * v i * v j) from
        Finset.sum_congr rfl (fun j _ => by ring)]
    rw [Finset.sum_sub_distrib]
  have hs : ∑ i, ∑ j, c i j * v j ^ 2 = ∑ i, ∑ j, c i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hsym j i]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun i _ => hsq i), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => hz i), Finset.sum_sub_distrib]
  rw [hs]
  ring

-- Scope: weighted input cost bound ∑ c z v_i v_j w ≤ L · Π'(1) when
-- z = exp(-w/L), L > 0, with c ≥ 0, m ≥ 0, k ≥ 0, v ≥ 0 (nonnegative solution).
theorem weighted_cost_bound (m k h v : ι → ℝ) (q c z w : ι → ι → ℝ) (L : ℝ)
    (hL : 0 < L)
    (hc : ∀ i j, c i j = m i * q i j) (hsym : ∀ i j, c i j = c j i)
    (hcnn : ∀ i j, 0 ≤ c i j) (hm : ∀ i, 0 ≤ m i) (hk : ∀ i, 0 ≤ k i)
    (hvnn : ∀ i, 0 ≤ v i)
    (hzw : ∀ i j, z i j = Real.exp (-(w i j / L)))
    (hv : ∀ i, (k i + ∑ j, q i j) * v i - ∑ j, q i j * z i j * v j = h i) :
    ∑ i, ∑ j, c i j * z i j * v i * v j * w i j ≤ L * ∑ i, m i * v i * h i := by
  have hL' : L ≠ 0 := hL.ne'
  have term : ∀ i j, c i j * z i j * v i * v j * w i j
      ≤ L * (c i j * (1 - z i j) * v i * v j) := by
    intro i j
    have key := mul_exp_neg_le (w i j / L)
    rw [← hzw i j] at key
    have hP : 0 ≤ c i j * v i * v j * L :=
      mul_nonneg (mul_nonneg (mul_nonneg (hcnn i j) (hvnn i)) (hvnn j)) hL.le
    have hwx : w i j = L * (w i j / L) := by field_simp
    have hm' := mul_le_mul_of_nonneg_left key hP
    rw [hwx]
    nlinarith [hm']
  have hD : 0 ≤ ∑ i, m i * k i * v i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hm i) (hk i)) (sq_nonneg _))
  have hS : 0 ≤ ∑ i, ∑ j, c i j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (hcnn i j) (sq_nonneg _)))
  have hT : ∑ i, ∑ j, c i j * (1 - z i j) * v i * v j ≤ ∑ i, m i * v i * h i := by
    rw [energy_identity m k h v q c z hc hsym hv]
    linarith
  calc ∑ i, ∑ j, c i j * z i j * v i * v j * w i j
      ≤ ∑ i, ∑ j, L * (c i j * (1 - z i j) * v i * v j) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => term i j))
    _ = L * ∑ i, ∑ j, c i j * (1 - z i j) * v i * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
    _ ≤ L * ∑ i, m i * v i * h i := mul_le_mul_of_nonneg_left hT hL.le

end MarkovEnergy

#print axioms MarkovEnergy.mul_exp_neg_le
#print axioms MarkovEnergy.energy_identity
#print axioms MarkovEnergy.weighted_cost_bound
