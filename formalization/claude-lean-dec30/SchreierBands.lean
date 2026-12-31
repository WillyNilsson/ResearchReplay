import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SchreierBands

The finite combinatorial and quantitative core of Lemma `choose`
("All lengths before all choices").

Abstract setting:
* `z : ℕ → ℝ` is a strictly increasing scale (in the paper `z j = 2^j`).
* `m : ℕ → ℝ` are monotone cutoffs `m_1 ≤ m_2 ≤ … ≤ m_{k+1}`.
* `J : ℕ → ℕ` is strictly increasing, with `z (J 0) ≥ m (k+1)`.

The retained band of index `i` is
`{j : m_i < z_j ≤ m_{i+1}} ∪ (J_{i-1}, J_i]`.

The infinite part of the lemma is NOT formalized here. This covers the
Ramsey thinnings, the coordinatewise limits `b_i` and the choice of
tuples. Those analytic and Ramsey-theoretic steps are separate. They enter
only through the three squared-sum hypotheses below: approximation of the
limit on `[0, J_{i-1}]`, the limiting tail beyond `m_{i+1}` and the actual
tail beyond `J_i`.
-/

namespace SchreierBands

open Classical

noncomputable section

/-- Membership of the coordinate `j` in the retained band of index `i`. -/
def inBand (z m : ℕ → ℝ) (J : ℕ → ℕ) (i j : ℕ) : Prop :=
  (m i < z j ∧ z j ≤ m (i + 1)) ∨ (J (i - 1) < j ∧ j ≤ J i)

-- Scope: pairwise disjointness of the retained bands for indices
-- `i < i' ≤ k`.
theorem bands_disjoint (z m : ℕ → ℝ) (J : ℕ → ℕ) (k : ℕ)
    (hz : StrictMono z) (hm : Monotone m) (hJ : StrictMono J)
    (hJ0 : m (k + 1) ≤ z (J 0)) {i i' : ℕ} (hii' : i < i') (hi' : i' ≤ k)
    (j : ℕ) : ¬ (inBand z m J i j ∧ inBand z m J i' j) := by
  rintro ⟨h1 | h1, h2 | h2⟩
  · have : m (i + 1) ≤ m i' := hm (by omega)
    linarith [h1.2, h2.1]
  · have hJ1 : J 0 ≤ J (i' - 1) := hJ.monotone (Nat.zero_le _)
    have hlt : J 0 < j := by omega
    have hzz : z (J 0) < z j := hz hlt
    have : m (i + 1) ≤ m (k + 1) := hm (by omega)
    linarith [h1.2]
  · have hJ1 : J 0 ≤ J (i - 1) := hJ.monotone (Nat.zero_le _)
    have hlt : J 0 < j := by omega
    have hzz : z (J 0) < z j := hz hlt
    have : m (i' + 1) ≤ m (k + 1) := hm (by omega)
    linarith [h2.2]
  · have : J i ≤ J (i' - 1) := hJ.monotone (by omega)
    omega

-- Scope: the residual above `m_i` outside the retained band has squared
-- `ℓ₂` mass at most `(3ε)^2`. This follows from the three squared-sum
-- hypotheses, for a finite profile `p` supported in `[0, N)` and a limit
-- `b`.
theorem residual_sq_le (z m : ℕ → ℝ) (J : ℕ → ℕ) (p b : ℕ → ℝ) (i N : ℕ) (ε : ℝ)
    (happrox : ∑ j ∈ (Finset.range N).filter (fun j => j ≤ J (i - 1)),
        (p j - b j) ^ 2 ≤ ε ^ 2)
    (hlim : ∑ j ∈ (Finset.range N).filter (fun j => m (i + 1) < z j),
        b j ^ 2 ≤ ε ^ 2)
    (htail : ∑ j ∈ (Finset.range N).filter (fun j => J i < j),
        p j ^ 2 ≤ ε ^ 2) :
    ∑ j ∈ (Finset.range N).filter (fun j => m i < z j ∧ ¬ inBand z m J i j),
        p j ^ 2 ≤ (3 * ε) ^ 2 := by
  rw [Finset.sum_filter] at happrox hlim htail ⊢
  have key : ∀ j, (if m i < z j ∧ ¬ inBand z m J i j then p j ^ 2 else 0) ≤
      2 * (if j ≤ J (i - 1) then (p j - b j) ^ 2 else 0)
      + 2 * (if m (i + 1) < z j then b j ^ 2 else 0)
      + (if J i < j then p j ^ 2 else 0) := by
    intro j
    have e1 : 0 ≤ (if j ≤ J (i - 1) then (p j - b j) ^ 2 else 0) :=
      ite_nonneg (sq_nonneg _) le_rfl
    have e2 : 0 ≤ (if m (i + 1) < z j then b j ^ 2 else 0) :=
      ite_nonneg (sq_nonneg _) le_rfl
    have e3 : 0 ≤ (if J i < j then p j ^ 2 else 0) :=
      ite_nonneg (sq_nonneg _) le_rfl
    by_cases hR : m i < z j ∧ ¬ inBand z m J i j
    · rw [if_pos hR]
      obtain ⟨h1, h2⟩ := hR
      have h2' : ¬ ((m i < z j ∧ z j ≤ m (i + 1)) ∨ (J (i - 1) < j ∧ j ≤ J i)) := h2
      have hz' : m (i + 1) < z j := by
        by_contra hc
        exact h2' (Or.inl ⟨h1, not_lt.mp hc⟩)
      have hj : j ≤ J (i - 1) ∨ J i < j := by
        by_cases ha : j ≤ J (i - 1)
        · exact Or.inl ha
        · right
          by_contra hc
          exact h2' (Or.inr ⟨by omega, by omega⟩)
      rw [if_pos hz']
      rcases hj with hj | hj
      · rw [if_pos hj]
        nlinarith [sq_nonneg (p j - 2 * b j)]
      · rw [if_pos hj]
        nlinarith [sq_nonneg (b j)]
    · rw [if_neg hR]
      linarith
  calc _ ≤ ∑ j ∈ Finset.range N,
        (2 * (if j ≤ J (i - 1) then (p j - b j) ^ 2 else 0)
        + 2 * (if m (i + 1) < z j then b j ^ 2 else 0)
        + (if J i < j then p j ^ 2 else 0)) :=
          Finset.sum_le_sum (fun j _ => key j)
    _ = 2 * ∑ j ∈ Finset.range N, (if j ≤ J (i - 1) then (p j - b j) ^ 2 else 0)
        + 2 * ∑ j ∈ Finset.range N, (if m (i + 1) < z j then b j ^ 2 else 0)
        + ∑ j ∈ Finset.range N, (if J i < j then p j ^ 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum,
            Finset.mul_sum]
    _ ≤ (3 * ε) ^ 2 := by nlinarith [sq_nonneg ε]

-- Scope: with `ε = 1/(4k)` the error norms `‖e_i‖₂`, namely the `ℓ₂` norms
-- of the residuals, sum to at most `1` over `i = 1, …, k`. This is the
-- condition `∑ ‖e_i‖₂ ≤ 1` of (bands). Infinite subsequence extraction is
-- separate and not formalized.
theorem error_sum_le_one (z m : ℕ → ℝ) (J : ℕ → ℕ) (p b : ℕ → ℕ → ℝ) (k N : ℕ)
    (hk : 1 ≤ k)
    (happrox : ∀ i ∈ Finset.Icc 1 k,
      ∑ j ∈ (Finset.range N).filter (fun j => j ≤ J (i - 1)),
        (p i j - b i j) ^ 2 ≤ (1 / (4 * (k : ℝ))) ^ 2)
    (hlim : ∀ i ∈ Finset.Icc 1 k,
      ∑ j ∈ (Finset.range N).filter (fun j => m (i + 1) < z j),
        b i j ^ 2 ≤ (1 / (4 * (k : ℝ))) ^ 2)
    (htail : ∀ i ∈ Finset.Icc 1 k,
      ∑ j ∈ (Finset.range N).filter (fun j => J i < j),
        p i j ^ 2 ≤ (1 / (4 * (k : ℝ))) ^ 2) :
    ∑ i ∈ Finset.Icc 1 k, Real.sqrt
      (∑ j ∈ (Finset.range N).filter (fun j => m i < z j ∧ ¬ inBand z m J i j),
        p i j ^ 2) ≤ 1 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hε : 0 ≤ 1 / (4 * (k : ℝ)) := by
    apply div_nonneg (by norm_num)
    linarith
  calc _ ≤ ∑ i ∈ Finset.Icc 1 k, 3 * (1 / (4 * (k : ℝ))) := by
          apply Finset.sum_le_sum
          intro i hi
          have h := residual_sq_le z m J (p i) (b i) i N (1 / (4 * (k : ℝ)))
            (happrox i hi) (hlim i hi) (htail i hi)
          calc _ ≤ Real.sqrt ((3 * (1 / (4 * (k : ℝ)))) ^ 2) := Real.sqrt_le_sqrt h
            _ = 3 * (1 / (4 * (k : ℝ))) := Real.sqrt_sq (by linarith)
    _ = (k : ℝ) * (3 * (1 / (4 * (k : ℝ)))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
    _ = 3 / 4 * ((k : ℝ) * (k : ℝ)⁻¹) := by ring
    _ = 3 / 4 := by rw [mul_inv_cancel₀ hk0]; norm_num
    _ ≤ 1 := by norm_num

end

end SchreierBands

#print axioms SchreierBands.bands_disjoint
#print axioms SchreierBands.residual_sq_le
#print axioms SchreierBands.error_sum_le_one
