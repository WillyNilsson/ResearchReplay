import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SchreierTelescope

Combinatorial telescoping step from the proof of Lemma `telescope`.

Setup: a full `m`-ary tree of depth `r` is stored by levels.
* Level `k` has the nodes `i < m^k`.
* The values are `f k i`.
* The children of node `i` at level `k` are the nodes `m*i + j` with `j < m` at level `k+1`.

This is the explicit successive grouping of an `m^r`-tuple into `m`-tuples.

The *increment* at an internal node is the mean of its children's values minus its own value.
In the paper this is the defect `Δ` of the group of `m` means.
-/

namespace SchreierTelescope

open Finset

/-- Mean of the values of the `m` children of node `i` at level `k`. -/
noncomputable def childMean (m : ℕ) (f : ℕ → ℕ → ℝ) (k i : ℕ) : ℝ :=
  (∑ j ∈ range m, f (k + 1) (m * i + j)) / (m : ℝ)

/-- Average child increment at internal node `(k, i)`. -/
noncomputable def increment (m : ℕ) (f : ℕ → ℕ → ℝ) (k i : ℕ) : ℝ :=
  childMean m f k i - f k i

/-- Mean of all values on level `k` (which has `m^k` nodes). -/
noncomputable def levelMean (m : ℕ) (f : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ range (m ^ k), f k i) / (m : ℝ) ^ k

/-- Regrouping a sum over `n*m` indices into `n` consecutive blocks of length `m`. -/
theorem sum_blocks (g : ℕ → ℝ) (m : ℕ) (n : ℕ) :
    ∑ i ∈ range (n * m), g i = ∑ i ∈ range n, ∑ j ∈ range m, g (m * i + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.mul_comm]

/-- Pulling a common divisor out of a finite sum. -/
theorem sum_div_const (s : Finset ℕ) (g : ℕ → ℝ) (c : ℝ) :
    ∑ x ∈ s, g x / c = (∑ x ∈ s, g x) / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- One level step: the change of the level mean is the mean of the node increments.
This is proved from the parent/child indexing, not assumed. -/
theorem level_step (m : ℕ) (hm : 0 < m) (f : ℕ → ℕ → ℝ) (k : ℕ) :
    levelMean m f (k + 1) - levelMean m f k
      = (∑ i ∈ range (m ^ k), increment m f k i) / (m : ℝ) ^ k := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold levelMean increment childMean
  rw [show m ^ (k + 1) = m ^ k * m from pow_succ m k, sum_blocks,
    Finset.sum_sub_distrib,
    sum_div_const (range (m ^ k)) (fun x => ∑ j ∈ range m, f (k + 1) (m * x + j)) (m : ℝ)]
  field_simp
  ring

/-- Scope: main telescoping statement.
Let `m ≥ 1` and let the tree have depth `r`.
Suppose the average leaf value minus the root value is `< r δ`.
Then some internal node (level `k < r`, index `i < m^k`) has average child increment `< δ`. -/
theorem exists_small_increment (m r : ℕ) (hm : 0 < m) (f : ℕ → ℕ → ℝ) (δ : ℝ)
    (h : levelMean m f r - f 0 0 < r * δ) :
    ∃ k < r, ∃ i < m ^ k, increment m f k i < δ := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ k, k ≤ r → f 0 0 + k * δ ≤ levelMean m f k := by
    intro k
    induction k with
    | zero => intro _; simp [levelMean]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hstep := level_step m hm f k
      have hpk : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hpos k
      have hsum : δ * (m : ℝ) ^ k ≤ ∑ i ∈ range (m ^ k), increment m f k i := by
        have hle : ∑ i ∈ range (m ^ k), δ ≤ ∑ i ∈ range (m ^ k), increment m f k i :=
          Finset.sum_le_sum (fun i hi => hcon k (by omega) i (Finset.mem_range.mp hi))
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hle
      have hge : δ ≤ (∑ i ∈ range (m ^ k), increment m f k i) / (m : ℝ) ^ k := by
        rw [le_div_iff₀ hpk]; exact hsum
      push_cast
      linarith
  have := key r le_rfl
  linarith

/-- Scope: homogeneous-by-height version (the Ramsey step).
Take a nonempty family of trees, each satisfying the hypothesis of `exists_small_increment`.
Assume the coloring "increment `< δ`" is homogeneous by height: at each level `k < r`,
either all nodes of all trees are good, or none is.
Then a single height `k < r` is good throughout the whole family. -/
theorem exists_uniform_height {T : Type*} (m r : ℕ) (hm : 0 < m)
    (f : T → ℕ → ℕ → ℝ) (δ : ℝ) (hT : Nonempty T)
    (h : ∀ t, levelMean m (f t) r - f t 0 0 < r * δ)
    (hom : ∀ k < r, (∀ t, ∀ i < m ^ k, increment m (f t) k i < δ) ∨
      (∀ t, ∀ i < m ^ k, ¬ increment m (f t) k i < δ)) :
    ∃ k < r, ∀ t, ∀ i < m ^ k, increment m (f t) k i < δ := by
  obtain ⟨t0⟩ := hT
  obtain ⟨k, hk, i, hi, hlt⟩ := exists_small_increment m r hm (f t0) δ (h t0)
  rcases hom k hk with hgood | hbad
  · exact ⟨k, hk, hgood⟩
  · exact absurd hlt (hbad t0 i hi)

end SchreierTelescope

#print axioms SchreierTelescope.exists_small_increment
#print axioms SchreierTelescope.exists_uniform_height
