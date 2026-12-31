import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SuffixHeight

/-- Closed form of a stair sum: `2 * ∑_{k<t} (a - k) = t (2a - t + 1)`. -/
theorem stair_sum (a : ℤ) (t : ℕ) :
    2 * ∑ k ∈ Finset.range t, (a - (k:ℤ)) = (t:ℤ) * (2 * a - t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-
Scope (positive sign of §5, finite form): `L j` plays the role of the suffix
lengths `L_{n,j}` at a fixed order `n`, with `0 ≤ L_j ≤ n - j` and descent by
at most one per step.  `C = 2 ∑_{i=0}^n L_i - L_0` is the counting quantity.
If the height `x = 2 L_j - (n - j)` satisfies `x ≥ (7/16) n`, then
`C + n ≥ (529/1024) n²`.  Proved via the prefix sum bound `∑_{i<j} L_i ≥ j L_j`,
the stair bound `2 ∑_{i ≥ j} L_i ≥ L_j (L_j + 1)`, `L_0 ≤ n`, and the endpoint
algebra (concavity in `p`) made explicit as a polynomial certificate.
-/
theorem large_height_exclusion (n j : ℕ) (L : ℕ → ℤ)
    (hb : ∀ i, i ≤ n → 0 ≤ L i ∧ L i ≤ (n:ℤ) - i)
    (hd : ∀ i, i < n → 0 ≤ L i - L (i+1) ∧ L i - L (i+1) ≤ 1)
    (hj : j ≤ n)
    (hh : 7 * (n:ℤ) ≤ 16 * (2 * L j - ((n:ℤ) - j))) :
    529 * (n:ℤ)^2 ≤ 1024 * ((2 * ∑ i ∈ Finset.range (n+1), L i - L 0) + n) := by
  have pre : ∀ k i, i + k = j → L j ≤ L i := by
    intro k
    induction k with
    | zero => intro i hi; rw [show i = j by omega]
    | succ k ih =>
      intro i hi
      have h1 := ih (i+1) (by omega)
      have h2 := (hd i (by omega)).1
      linarith
  have stair : ∀ k : ℕ, j + k ≤ n → L j - (k:ℤ) ≤ L (j+k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := (hd (j+k) (by omega)).2
      have h3 : L (j + (k+1)) = L (j+k+1) := rfl
      have h4 : ((k+1:ℕ):ℤ) = (k:ℤ) + 1 := by push_cast; ring
      rw [h3, h4]
      linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  have hLj := hb j hj
  have hL0 := hb 0 (Nat.zero_le _)
  obtain ⟨an, han⟩ : ∃ an : ℕ, (an:ℤ) = L j := ⟨(L j).toNat, Int.toNat_of_nonneg hLj.1⟩
  have hnm : (n:ℤ) = j + m := by rw [hm]; push_cast; ring
  have hanm : an ≤ m := by
    have : (an:ℤ) ≤ (m:ℤ) := by
      rw [han]; have := hLj.2; linarith
    exact_mod_cast this
  have hsplit : ∑ i ∈ Finset.range (n+1), L i
      = ∑ i ∈ Finset.range j, L i + ∑ k ∈ Finset.range (m+1), L (j+k) := by
    rw [show n + 1 = j + (m+1) by omega, Finset.sum_range_add]
  have hP : (j:ℤ) * L j ≤ ∑ i ∈ Finset.range j, L i := by
    have h : ∑ i ∈ Finset.range j, L j ≤ ∑ i ∈ Finset.range j, L i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact pre (j - i) i (by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  have hS1 : ∑ k ∈ Finset.range an, L (j+k) ≤ ∑ k ∈ Finset.range (m+1), L (j+k) := by
    have hsub : Finset.range an ⊆ Finset.range (m+1) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      apply Finset.mem_range.mpr
      omega
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro k hk _
    have hk' := Finset.mem_range.mp hk
    have hkn : j + k ≤ n := by omega
    exact (hb (j+k) hkn).1
  have hS2 : ∑ k ∈ Finset.range an, (L j - (k:ℤ)) ≤ ∑ k ∈ Finset.range an, L (j+k) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hkn : j + k ≤ n := by omega
    exact stair k hkn
  have hS3 := stair_sum (L j) an
  rw [han] at hS3
  have hS : L j * L j + L j ≤ 2 * ∑ k ∈ Finset.range (m+1), L (j+k) := by
    nlinarith
  have hn0 : (0:ℤ) ≤ n := Nat.cast_nonneg _
  have hj0 : (0:ℤ) ≤ j := Nat.cast_nonneg _
  have hA : 0 ≤ 32 * L j + 16 * (j:ℤ) - 23 * n := by linarith
  have hA' : 0 ≤ 32 * L j + 16 * (j:ℤ) + 23 * n := by linarith [hLj.1]
  have h4 : 0 ≤ 4 * L j - j := by linarith [hLj.1, hLj.2]
  have key : 529 * (n:ℤ)^2 ≤ 1024 * (L j * L j + 2 * j * L j) := by
    nlinarith [mul_nonneg hA hA', mul_nonneg hj0 h4]
  have hL0' : L 0 ≤ n := by simpa using hL0.2
  rw [hsplit]
  nlinarith [hP, hS, key, hL0', hLj.1]

/-
Scope (negative sign of §5, transfer step): `x m` stands for the signed height
`x_{m,j} = 2 L_{m,j} - (m - j)` of a fixed suffix start `j`.  The recurrence
hypotheses encode: no complexity jump at steps `n+i → n+i+1` (`i < d`), so the
height drops by one, and a jump at `n+d → n+d+1 = l`, where `x_l = 1 - x_{l-1}`
(Berlekamp–Massey update `L' = (l - j) - L`).  The existence of a next jump
(nonrationality of the tail) is taken as given via the parameter `d`.
Conclusion: `x_l = -x_n + (l - n)` and a negative height `≥ (7/16) n` becomes
a positive height `≥ (7/16) l` at `l`.
-/
theorem neg_transfer (x : ℕ → ℤ) (n d : ℕ)
    (hstep : ∀ i, i < d → x (n+i+1) = x (n+i) - 1)
    (hjump : x (n+d+1) = 1 - x (n+d))
    (hneg : 7 * (n:ℤ) ≤ 16 * (- x n)) :
    x (n+d+1) = -x n + ((n+d+1 : ℕ):ℤ) - n ∧
      7 * ((n+d+1 : ℕ):ℤ) ≤ 16 * x (n+d+1) := by
  have hdesc : ∀ i, i ≤ d → x (n+i) = x n - i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstep i (by omega)
      have h3 : x (n + (i+1)) = x (n+i+1) := rfl
      rw [h3, h2, h1]
      push_cast
      ring
  have hx := hdesc d le_rfl
  have hn0 : (0:ℤ) ≤ n := Nat.cast_nonneg _
  have hd0 : (0:ℤ) ≤ d := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · rw [hjump, hx]; push_cast; ring
  · rw [hjump, hx]; push_cast; linarith

end SuffixHeight

#print axioms SuffixHeight.large_height_exclusion
#print axioms SuffixHeight.neg_transfer
