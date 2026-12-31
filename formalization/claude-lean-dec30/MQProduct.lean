import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MQMask

/-!
# MQProduct: the product estimate

For each middle index `k : K` we have nonnegative row weights `p k i` and column
weights `q k j`. Their totals are `α k = ∑ᵢ p k i` and `β k = ∑ⱼ q k j`.
They satisfy the pointwise bounds `p k i ≤ m k` and `q k j ≤ n k`, with `m k, n k ≥ 0`.
In the draft, `m k` and `n k` are maxima of nonnegative numbers.

Assume `∑ α² ≤ a²`, `∑ β² ≤ b²`, `∑ m² ≤ A²` and `∑ n² ≤ B²` with `a, b, A, B ≥ 0`.
Then the total masked incidence sum `T` satisfies `T² ≤ a b (A b + a B)`.

There is no normalization step and no division, so zero totals are allowed.
-/

namespace MQProduct

open Finset

/-- Combining pointwise bounds by finite Cauchy–Schwarz, with no division:
if `S k ^ 2 ≤ u k * w k` with `u, w ≥ 0`, then `(∑ S)² ≤ (∑ u)(∑ w)`. -/
lemma combine {K : Type*} [Fintype K] (S u w : K → ℝ)
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (hS : ∀ k, S k ^ 2 ≤ u k * w k) :
    (∑ k, S k) ^ 2 ≤ (∑ k, u k) * (∑ k, w k) := by
  have hpt : ∀ k, |S k| ≤ Real.sqrt (u k) * Real.sqrt (w k) := by
    intro k
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hu k)]
    exact Real.sqrt_le_sqrt (hS k)
  have h1 : |∑ k, S k| ≤ ∑ k, Real.sqrt (u k) * Real.sqrt (w k) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => hpt k))
  have hc : (∑ k, Real.sqrt (u k) * Real.sqrt (w k)) ^ 2
      ≤ (∑ k, Real.sqrt (u k) ^ 2) * ∑ k, Real.sqrt (w k) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ k, Real.sqrt (u k) ^ 2 = ∑ k, u k :=
    Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hu k))
  have h3 : ∑ k, Real.sqrt (w k) ^ 2 = ∑ k, w k :=
    Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hw k))
  rw [h2, h3] at hc
  have h0 := abs_nonneg (∑ k, S k)
  have hsq : (∑ k, S k) ^ 2 = |∑ k, S k| ^ 2 := (sq_abs _).symm
  rw [hsq]
  nlinarith [mul_le_mul h1 h1 h0 (le_trans h0 h1)]

lemma le_of_sq_le {X c : ℝ} (hc : 0 ≤ c) (h : X ^ 2 ≤ c ^ 2) : X ≤ c := by
  by_contra hx
  push_neg at hx
  nlinarith [mul_pos (sub_pos.2 hx) (by linarith : (0:ℝ) < X + c)]

/-- Cauchy–Schwarz with norm bounds: `∑ x y ≤ c d`. -/
lemma cs_bound {K : Type*} [Fintype K] (x y : K → ℝ) (c d : ℝ)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : ∑ k, x k ^ 2 ≤ c ^ 2) (hy : ∑ k, y k ^ 2 ≤ d ^ 2) :
    ∑ k, x k * y k ≤ c * d := by
  apply le_of_sq_le (mul_nonneg hc hd)
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ x y
  have h2 : (∑ k, x k ^ 2) * (∑ k, y k ^ 2) ≤ c ^ 2 * d ^ 2 :=
    mul_le_mul hx hy (sum_nonneg (fun k _ => sq_nonneg _)) (sq_nonneg _)
  rw [mul_pow]
  linarith

/-- Product estimate (main theorem).
For every middle index, apply `MQMask.key_incidence` to get the pointwise bound.
Combine these bounds with `combine` and three applications of Cauchy–Schwarz.
Conclusion: `(∑ₖ∑ᵢ∑ⱼ 1_H pₖᵢ qₖⱼ)² ≤ a b (A b + a B)`. -/
theorem product_estimate {K ι κ : Type*} [Fintype K] [Fintype ι] [Fintype κ]
    (H : ι → κ → Prop) [∀ i j, Decidable (H i j)]
    (p : K → ι → ℝ) (q : K → κ → ℝ) (α β m n : K → ℝ) (a b A B : ℝ)
    (hp : ∀ k i, 0 ≤ p k i) (hq : ∀ k j, 0 ≤ q k j)
    (hα : ∀ k, α k = ∑ i, p k i) (hβ : ∀ k, β k = ∑ j, q k j)
    (hpm : ∀ k i, p k i ≤ m k) (hqn : ∀ k j, q k j ≤ n k)
    (hm : ∀ k, 0 ≤ m k) (hn : ∀ k, 0 ≤ n k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hαa : ∑ k, α k ^ 2 ≤ a ^ 2) (hβb : ∑ k, β k ^ 2 ≤ b ^ 2)
    (hmA : ∑ k, m k ^ 2 ≤ A ^ 2) (hnB : ∑ k, n k ^ 2 ≤ B ^ 2)
    (hH : ∀ j j' : κ, j ≠ j' → ∀ i i' : ι, H i j → H i j' → H i' j → H i' j' → i = i') :
    (∑ k, ∑ i, ∑ j, MQMask.ind H i j * p k i * q k j) ^ 2 ≤ a * b * (A * b + a * B) := by
  have hαn : ∀ k, 0 ≤ α k := fun k => by
    rw [hα k]; exact sum_nonneg (fun i _ => hp k i)
  have hβn : ∀ k, 0 ≤ β k := fun k => by
    rw [hβ k]; exact sum_nonneg (fun j _ => hq k j)
  have hk : ∀ k, (∑ i, ∑ j, MQMask.ind H i j * p k i * q k j) ^ 2
      ≤ (α k * β k) * (m k * β k + n k * α k) := by
    intro k
    have h := MQMask.key_incidence H (p k) (q k) (m k) (n k) (hp k) (hq k)
      (hpm k) (hqn k) hH
    rw [hα k, hβ k]
    calc (∑ i, ∑ j, MQMask.ind H i j * p k i * q k j) ^ 2
        ≤ (∑ i, p k i) * (∑ j, q k j) * (m k * (∑ j, q k j) + n k * (∑ i, p k i)) := h
      _ = ((∑ i, p k i) * (∑ j, q k j)) * (m k * (∑ j, q k j) + n k * (∑ i, p k i)) := by
          ring
  have hcomb := combine (fun k => ∑ i, ∑ j, MQMask.ind H i j * p k i * q k j)
    (fun k => α k * β k) (fun k => m k * β k + n k * α k)
    (fun k => mul_nonneg (hαn k) (hβn k))
    (fun k => add_nonneg (mul_nonneg (hm k) (hβn k)) (mul_nonneg (hn k) (hαn k))) hk
  have h1 : ∑ k, α k * β k ≤ a * b := cs_bound α β a b ha hb hαa hβb
  have h2 : ∑ k, m k * β k ≤ A * b := cs_bound m β A b hA hb hmA hβb
  have h3 : ∑ k, n k * α k ≤ B * a := cs_bound n α B a hB ha hnB hαa
  have hsplit : ∑ k, (m k * β k + n k * α k) = ∑ k, m k * β k + ∑ k, n k * α k :=
    Finset.sum_add_distrib
  have hw0 : 0 ≤ ∑ k, (m k * β k + n k * α k) :=
    sum_nonneg (fun k _ => add_nonneg (mul_nonneg (hm k) (hβn k)) (mul_nonneg (hn k) (hαn k)))
  have hw : ∑ k, (m k * β k + n k * α k) ≤ A * b + B * a := by
    rw [hsplit]; linarith
  calc (∑ k, ∑ i, ∑ j, MQMask.ind H i j * p k i * q k j) ^ 2
      ≤ (∑ k, α k * β k) * (∑ k, (m k * β k + n k * α k)) := hcomb
    _ ≤ (a * b) * (A * b + B * a) := mul_le_mul h1 hw hw0 (mul_nonneg ha hb)
    _ = a * b * (A * b + a * B) := by ring

end MQProduct

#print axioms MQProduct.combine
#print axioms MQProduct.product_estimate
