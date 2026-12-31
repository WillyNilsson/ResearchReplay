import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GowersDepth: the uniform mean defect step of the drift lemma

`e : ℕ → ℝ` is the array of expected energies `e_j` at depths `j = 0, …, D`.
Monotonicity is assumed only on levels `0..D`.

* `tele` : the exact telescoping identity
  `∑_{j=0}^{m} (e(j+k) - e j) = ∑_{i<k} (e(m+1+i) - e i)`.
* `sum_defect_le` : `∑_{j=0}^{⌊D/2⌋} (e(j+k) - e j) ≤ k (e D - e 0)` for `k ≤ ⌊D/2⌋`.
* `mean_defect_le` : the uniform mean over the `⌊D/2⌋+1` depths is
  `≤ (2k/D)(e D - e 0)`.
* `mean_defect_le_sqrt` : if `e D - e 0 ≤ √D + log 2`, the mean is
  `≤ (2k/D)(√D + log 2)`.
* `block_telescope` : for `r = ⌊D/H⌋`, the `H` blockwise increments telescope to
  `e(Hr) - e 0`, which is `≤ e D - e 0`.
-/

namespace GowersDepth

open Finset

/-- Exact telescoping identity behind the defect sum. -/
theorem tele (e : ℕ → ℝ) (m k : ℕ) :
    ∑ j ∈ range (m + 1), (e (j + k) - e j) = ∑ i ∈ range k, (e (m + 1 + i) - e i) := by
  have h1 : ∀ j, ∑ i ∈ range k, (e (j + (i + 1)) - e (j + i)) = e (j + k) - e j := by
    intro j
    have h := Finset.sum_range_sub (fun i => e (j + i)) k
    simp only [Nat.add_zero] at h
    exact h
  calc ∑ j ∈ range (m + 1), (e (j + k) - e j)
      = ∑ j ∈ range (m + 1), ∑ i ∈ range k, (e (j + (i + 1)) - e (j + i)) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        exact (h1 j).symm
    _ = ∑ i ∈ range k, ∑ j ∈ range (m + 1), (e (j + (i + 1)) - e (j + i)) :=
        Finset.sum_comm
    _ = ∑ i ∈ range k, (e (m + 1 + i) - e i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have h := Finset.sum_range_sub (fun j => e (j + i)) (m + 1)
        simp only [Nat.zero_add] at h
        rw [← h]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [show j + (i + 1) = j + 1 + i by omega]

/-- Scope: defect sum bound `∑_{j=0}^{⌊D/2⌋} (e(j+k)-e j) ≤ k (e D - e 0)`
for `e` monotone on levels `0..D` and `k ≤ ⌊D/2⌋`. -/
theorem sum_defect_le (e : ℕ → ℝ) (D k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ D → e i ≤ e j) (hk : k ≤ D / 2) :
    ∑ j ∈ range (D / 2 + 1), (e (j + k) - e j) ≤ (k : ℝ) * (e D - e 0) := by
  rw [tele]
  calc ∑ i ∈ range k, (e (D / 2 + 1 + i) - e i)
      ≤ ∑ i ∈ range k, (e D - e 0) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have h1 : e (D / 2 + 1 + i) ≤ e D := hmono _ _ (by omega) le_rfl
        have h2 : e 0 ≤ e i := hmono _ _ (Nat.zero_le i) (by omega)
        linarith
    _ = (k : ℝ) * (e D - e 0) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Scope: the uniform mean over depths `0..⌊D/2⌋` of the `k`-step defect
is at most `(2k/D)(e D - e 0)`. -/
theorem mean_defect_le (e : ℕ → ℝ) (D k : ℕ) (hD : 0 < D)
    (hmono : ∀ i j, i ≤ j → j ≤ D → e i ≤ e j) (hk : k ≤ D / 2) :
    (∑ j ∈ range (D / 2 + 1), (e (j + k) - e j)) / (((D / 2 : ℕ) : ℝ) + 1)
      ≤ 2 * k / D * (e D - e 0) := by
  have hS := sum_defect_le e D k hmono hk
  have hΔ : 0 ≤ e D - e 0 := by
    have := hmono 0 D (Nat.zero_le D) le_rfl
    linarith
  have hpos : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hnat : D < 2 * (D / 2 + 1) := by omega
  have hcast : (D : ℝ) < 2 * (((D / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
  have hq : 1 ≤ 2 * (((D / 2 : ℕ) : ℝ) + 1) / D := by
    rw [le_div_iff₀ hDpos]
    linarith
  have hkΔ : 0 ≤ (k : ℝ) * (e D - e 0) := mul_nonneg (Nat.cast_nonneg k) hΔ
  rw [div_le_iff₀ hpos]
  have heq : 2 * (k : ℝ) / D * (e D - e 0) * (((D / 2 : ℕ) : ℝ) + 1)
      = ((k : ℝ) * (e D - e 0)) * (2 * (((D / 2 : ℕ) : ℝ) + 1) / D) := by ring
  rw [heq]
  calc ∑ j ∈ range (D / 2 + 1), (e (j + k) - e j)
      ≤ (k : ℝ) * (e D - e 0) := hS
    _ = ((k : ℝ) * (e D - e 0)) * 1 := by ring
    _ ≤ ((k : ℝ) * (e D - e 0)) * (2 * (((D / 2 : ℕ) : ℝ) + 1) / D) :=
        mul_le_mul_of_nonneg_left hq hkΔ

/-- Scope: with the energy increment bound `e D - e 0 ≤ √D + log 2`
(the upper bound `Δ_D ≤ √D + log 2`, taken as a hypothesis), the mean
`k`-step defect is at most `(2k/D)(√D + log 2)`. -/
theorem mean_defect_le_sqrt (e : ℕ → ℝ) (D k : ℕ) (hD : 0 < D)
    (hmono : ∀ i j, i ≤ j → j ≤ D → e i ≤ e j) (hk : k ≤ D / 2)
    (hΔ : e D - e 0 ≤ Real.sqrt D + Real.log 2) :
    (∑ j ∈ range (D / 2 + 1), (e (j + k) - e j)) / (((D / 2 : ℕ) : ℝ) + 1)
      ≤ 2 * k / D * (Real.sqrt D + Real.log 2) := by
  have h := mean_defect_le e D k hD hmono hk
  have hc : 0 ≤ 2 * (k : ℝ) / D := by
    apply div_nonneg
    · have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    · exact Nat.cast_nonneg D
  exact le_trans h (mul_le_mul_of_nonneg_left hΔ hc)

/-- Scope: blockwise telescoping for the lower bound. With `r = ⌊D/H⌋`, the
increments over the `H` blocks `[a r, (a+1) r]` sum exactly to `e(H r) - e 0`,
and this is at most `e D - e 0` by monotonicity on `0..D`. -/
theorem block_telescope (e : ℕ → ℝ) (D H : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ D → e i ≤ e j) :
    ∑ a ∈ range H, (e ((a + 1) * (D / H)) - e (a * (D / H))) = e (H * (D / H)) - e 0 ∧
    ∑ a ∈ range H, (e ((a + 1) * (D / H)) - e (a * (D / H))) ≤ e D - e 0 := by
  have h := Finset.sum_range_sub (fun a => e (a * (D / H))) H
  simp only [Nat.zero_mul] at h
  refine ⟨h, ?_⟩
  rw [h]
  have := hmono (H * (D / H)) D (Nat.mul_div_le D H) le_rfl
  linarith

end GowersDepth

#print axioms GowersDepth.tele
#print axioms GowersDepth.sum_defect_le
#print axioms GowersDepth.mean_defect_le
#print axioms GowersDepth.mean_defect_le_sqrt
#print axioms GowersDepth.block_telescope
