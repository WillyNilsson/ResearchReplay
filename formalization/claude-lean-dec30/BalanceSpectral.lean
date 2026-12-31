import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BalanceSpectral

A formalization of the quantitative "spectral error of less than two" lemma
(Section 4 of `balance.tex`).

* `pos_part_formula`: if real numbers `x i` over a finite index set sum to zero,
  then `(∑ |x i|) / 2 = ∑ (x i)₊`.
* `spectral_error`: a submultiset sum that equals a weighted defect
  `∑ a j * d j` (with `a j > 0` integers and `d j` naturals) is bounded by
  `(∑ |x i|) / 2`. If `∑ |x i| < 2`, then every `d j = 0`.
* `trace_commutator_block`: a commutator has zero trace on a stable
  coordinate subspace. Stability is expressed by vanishing matrix entries.
* `spectral_error_commutators`: the bound for `T = H - ∑ [A ν, B ν]`.

Background isolated as a hypothesis: the link between the trace of `T` on
`W` and the eigenvalues of `T` is not proved here. That link is the
characteristic polynomial and root multiset argument. It is taken as explicit
data. There are real numbers `x` (real parts of the eigenvalues, counted with
multiplicity) with total sum `0` (`tr T = 0`). There is a submultiset `S`
whose sum equals the trace of `T` on `W`.
-/

namespace BalanceSpectral

open Finset

/-- Positive-part formula: if `∑ x = 0`, then `(∑ |x|)/2 = ∑ max x 0`. -/
theorem pos_part_formula {Ω : Type*} [Fintype Ω] (x : Ω → ℝ)
    (h : ∑ i, x i = 0) :
    (∑ i, |x i|) / 2 = ∑ i, max (x i) 0 := by
  have key : ∀ t : ℝ, |t| = 2 * max t 0 - t := by
    intro t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_left ht]; ring
    · rw [abs_of_nonpos ht, max_eq_right ht]; ring
  have hs : ∑ i, |x i| = 2 * ∑ i, max (x i) 0 - ∑ i, x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => key (x i))
  rw [hs, h]; ring

/-- A submultiset sum is bounded by the total positive part. -/
theorem subset_sum_le {Ω : Type*} [Fintype Ω] (x : Ω → ℝ) (s : Finset Ω) :
    ∑ i ∈ s, x i ≤ ∑ i, max (x i) 0 := by
  calc ∑ i ∈ s, x i ≤ ∑ i ∈ s, max (x i) 0 :=
        Finset.sum_le_sum (fun i _ => le_max_left _ _)
    _ ≤ ∑ i, max (x i) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun i _ _ => le_max_right _ _)

/-- Scope: the quantitative spectral error lemma with finite weighted grade
slots. This includes the integer threshold: an absolute mass `< 2` forces all
defects to vanish. -/
theorem spectral_error {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    (x : Ω → ℝ) (hx : ∑ i, x i = 0) (s : Finset Ω)
    (a : κ → ℤ) (ha : ∀ j, 0 < a j) (d : κ → ℕ)
    (hsum : ∑ i ∈ s, x i = ∑ j, (a j : ℝ) * (d j : ℝ)) :
    (∑ i, |x i|) / 2 = ∑ i, max (x i) 0 ∧
    0 ≤ ∑ j, a j * (d j : ℤ) ∧
    ((∑ j, a j * (d j : ℤ) : ℤ) : ℝ) ≤ (∑ i, |x i|) / 2 ∧
    ((∑ i, |x i|) < 2 → ∀ j, d j = 0) := by
  have hpos := pos_part_formula x hx
  have hD : ((∑ j, a j * (d j : ℤ) : ℤ) : ℝ) = ∑ j, (a j : ℝ) * (d j : ℝ) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  have hnn : ∀ j ∈ (Finset.univ : Finset κ), 0 ≤ a j * (d j : ℤ) :=
    fun j _ => mul_nonneg (le_of_lt (ha j)) (by omega)
  have hD0 : 0 ≤ ∑ j, a j * (d j : ℤ) := Finset.sum_nonneg hnn
  have hle : ((∑ j, a j * (d j : ℤ) : ℤ) : ℝ) ≤ (∑ i, |x i|) / 2 := by
    rw [hD, ← hsum, hpos]
    exact subset_sum_le x s
  refine ⟨hpos, hD0, hle, ?_⟩
  intro hlt j
  have h1 : ((∑ j, a j * (d j : ℤ) : ℤ) : ℝ) < 1 := by linarith
  have h2 : (∑ j, a j * (d j : ℤ) : ℤ) < 1 := by exact_mod_cast h1
  have h3 : (∑ j, a j * (d j : ℤ) : ℤ) = 0 := by omega
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h3 j (Finset.mem_univ j)
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd h5 (ne_of_gt (ha j))
  · exact_mod_cast h5

/-- A commutator has zero trace on a stable coordinate subspace `s`.
Stability means `M i j = 0` when `j ∈ s` and `i ∉ s`. -/
theorem trace_commutator_block {n : Type*} [Fintype n] (A B : Matrix n n ℝ)
    (s : Finset n)
    (hA : ∀ i j, j ∈ s → i ∉ s → A i j = 0)
    (hB : ∀ i j, j ∈ s → i ∉ s → B i j = 0) :
    ∑ i ∈ s, (A * B - B * A) i i = 0 := by
  have h1 : ∀ i ∈ s, (A * B) i i = ∑ k ∈ s, A i k * B k i := by
    intro i hi
    rw [Matrix.mul_apply]; symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro k _ hk
    rw [hB k i hi hk, mul_zero]
  have h2 : ∀ i ∈ s, (B * A) i i = ∑ k ∈ s, B i k * A k i := by
    intro i hi
    rw [Matrix.mul_apply]; symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro k _ hk
    rw [hA k i hi hk, mul_zero]
  have h3 : ∑ i ∈ s, ∑ k ∈ s, A i k * B k i = ∑ i ∈ s, ∑ k ∈ s, B i k * A k i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    ring
  have h4 : ∑ i ∈ s, (A * B - B * A) i i
      = ∑ i ∈ s, (A * B) i i - ∑ i ∈ s, (B * A) i i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.sub_apply]
  rw [h4, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, h3, sub_self]

/-- Scope: the derived bound for `T = H - ∑ ν [A ν, B ν]` with every `A ν`
and `B ν` preserving the coordinate subspace `W`. The trace of `H` on `W` is
the weighted defect `∑ a j * d j`. The spectral background is an explicit
hypothesis (see module docstring). The real parts `x` of the eigenvalues sum
to `0`, and a submultiset `S` sums to the trace of `T` on `W`. -/
theorem spectral_error_commutators {n Ω κ ρ : Type*}
    [Fintype n] [Fintype Ω] [Fintype κ] [Fintype ρ]
    (H T : Matrix n n ℝ) (A B : ρ → Matrix n n ℝ) (W : Finset n)
    (hT : T = H - ∑ ν, (A ν * B ν - B ν * A ν))
    (hA : ∀ ν i j, j ∈ W → i ∉ W → A ν i j = 0)
    (hB : ∀ ν i j, j ∈ W → i ∉ W → B ν i j = 0)
    (a : κ → ℤ) (ha : ∀ j, 0 < a j) (d : κ → ℕ)
    (hH : ∑ i ∈ W, H i i = ∑ j, (a j : ℝ) * (d j : ℝ))
    -- spectral background (isolated hypothesis)
    (x : Ω → ℝ) (hx : ∑ i, x i = 0) (S : Finset Ω)
    (hS : ∑ i ∈ S, x i = ∑ i ∈ W, T i i) :
    ∑ i ∈ W, T i i = ∑ j, (a j : ℝ) * (d j : ℝ) ∧
    0 ≤ ∑ j, a j * (d j : ℤ) ∧
    ((∑ j, a j * (d j : ℤ) : ℤ) : ℝ) ≤ (∑ i, |x i|) / 2 ∧
    ((∑ i, |x i|) < 2 → ∀ j, d j = 0) := by
  have hc : ∀ ν, ∑ i ∈ W, (A ν * B ν - B ν * A ν) i i = 0 :=
    fun ν => trace_commutator_block (A ν) (B ν) W (hA ν) (hB ν)
  have htr : ∑ i ∈ W, T i i = ∑ i ∈ W, H i i := by
    calc ∑ i ∈ W, T i i
        = ∑ i ∈ W, (H i i - ∑ ν, (A ν * B ν - B ν * A ν) i i) := by
          apply Finset.sum_congr rfl; intro i _
          rw [hT, Matrix.sub_apply, Matrix.sum_apply]
      _ = ∑ i ∈ W, H i i - ∑ ν, ∑ i ∈ W, (A ν * B ν - B ν * A ν) i i := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm]
      _ = ∑ i ∈ W, H i i := by
          rw [Finset.sum_eq_zero (fun ν _ => hc ν), sub_zero]
  have htr' : ∑ i ∈ W, T i i = ∑ j, (a j : ℝ) * (d j : ℝ) := by rw [htr, hH]
  have hsum : ∑ i ∈ S, x i = ∑ j, (a j : ℝ) * (d j : ℝ) := by rw [hS, htr']
  obtain ⟨_, h2, h3, h4⟩ := spectral_error x hx S a ha d hsum
  exact ⟨htr', h2, h3, h4⟩

end BalanceSpectral

#print axioms BalanceSpectral.pos_part_formula
#print axioms BalanceSpectral.spectral_error
#print axioms BalanceSpectral.trace_commutator_block
#print axioms BalanceSpectral.spectral_error_commutators
