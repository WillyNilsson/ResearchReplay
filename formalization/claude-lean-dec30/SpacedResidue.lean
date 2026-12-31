import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Module SpacedResidue.  Purely arithmetic part of Sections 2–3, with `m = 3n`.
Labels `j` are natural numbers `0 ≤ j < 3n`.
* `d n j  = ⌊(m-j-1)/n⌋` (multiplicity in `U_0 = H^0(K_X)`), overridden to `0` at `j = 0`;
* `d' n j = ⌊(m-j)/n⌋`   (multiplicity in `U_1 = H^0(K_X+T)`), overridden to `0` at `j = 0`;
* `h1m n j = d n j + d n (m-j)` (multiplicity in `H^1 = H^{1,0} ⊕ H^{0,1}`, via conjugation),
  `0` at `j = 0`.
The selected triples are `t n r = (r, r+n, r+2n)` with `0 ≤ r < n`; permutations are
encoded by `σ : Equiv.Perm (Fin 3)`.  No geometry is formalized.
For the total dimension, the six orderings are listed explicitly as `perms : Fin 6 → Perm (Fin 3)`
(the `Fintype` instance on `Perm (Fin 3)` is not available with the allowed imports).
-/

namespace SpacedResidue

open Finset

def d (n j : ℕ) : ℕ := if j = 0 then 0 else (3 * n - j - 1) / n

def d' (n j : ℕ) : ℕ := if j = 0 then 0 else (3 * n - j) / n

def h1m (n j : ℕ) : ℕ := if j = 0 then 0 else d n j + d n (3 * n - j)

def t (n r : ℕ) : Fin 3 → ℕ := ![r, r + n, r + 2 * n]

/-- The six orderings of three coordinates. -/
def perms : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

lemma d_eq (n j k : ℕ) (hn : 0 < n) (hj : j ≠ 0) (h1 : k * n ≤ 3 * n - j - 1)
    (h2 : 3 * n - j - 1 < k * n + n) : d n j = k := by
  unfold d
  rw [if_neg hj]
  apply le_antisymm
  · have := (Nat.div_lt_iff_lt_mul hn).2
      (show 3 * n - j - 1 < (k + 1) * n by rw [Nat.add_mul, one_mul]; exact h2)
    exact Nat.lt_succ_iff.mp this
  · exact (Nat.le_div_iff_mul_le hn).2 h1

lemma h_eq (n j : ℕ) (hj : j ≠ 0) : h1m n j = d n j + d n (3 * n - j) := by
  unfold h1m
  rw [if_neg hj]

lemma hval (n r : ℕ) (hn : 2 ≤ n) (hr0 : 0 < r) (hr : r < n) :
    h1m n r = 2 ∧ h1m n (r + n) = 2 ∧ h1m n (r + 2 * n) = 2 := by
  have hn0 : 0 < n := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h_eq n r (by omega), d_eq n r 2 hn0 (by omega) (by omega) (by omega),
      d_eq n (3 * n - r) 0 hn0 (by omega) (by omega) (by omega)]
  · rw [h_eq n (r + n) (by omega), d_eq n (r + n) 1 hn0 (by omega) (by omega) (by omega),
      d_eq n (3 * n - (r + n)) 1 hn0 (by omega) (by omega) (by omega)]
  · rw [h_eq n (r + 2 * n) (by omega),
      d_eq n (r + 2 * n) 0 hn0 (by omega) (by omega) (by omega),
      d_eq n (3 * n - (r + 2 * n)) 2 hn0 (by omega) (by omega) (by omega)]

lemma prod_perm (n r : ℕ) (f : ℕ → ℕ) (σ : Equiv.Perm (Fin 3)) :
    ∏ i, f (t n r (σ i)) = f r * f (r + n) * f (r + 2 * n) := by
  rw [Equiv.prod_comp σ (fun i => f (t n r i))]
  simp [Fin.prod_univ_three, t]

-- Exclusion 1: no permuted selected triple has two zero entries.
theorem no_two_zeros (n r : ℕ) (hn : 2 ≤ n) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3)
    (hij : i ≠ j) : ¬ (t n r (σ i) = 0 ∧ t n r (σ j) = 0) := by
  have key : ∀ a b : Fin 3, a ≠ b → ¬ (t n r a = 0 ∧ t n r b = 0) := by
    intro a b hab hz
    fin_cases a <;> fin_cases b <;> simp_all [t]
  exact key _ _ (σ.injective.ne hij)

-- Exclusion 2: all triple products of `d'` vanish on permuted selected triples.
theorem dprime_prod (n r : ℕ) (_hn : 2 ≤ n) (hr : r < n) (σ : Equiv.Perm (Fin 3)) :
    ∏ i, d' n (t n r (σ i)) = 0 := by
  rw [prod_perm]
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    simp [d']
  · have : d' n (r + 2 * n) = 0 := by
      unfold d'
      rw [if_neg (by omega), Nat.div_eq_of_lt (by omega)]
    rw [this, mul_zero]

-- Exclusion 3: a zero coordinate forces the other two `d`-multiplicities to have product 0.
theorem zero_coord (n r : ℕ) (hn : 2 ≤ n) (σ : Equiv.Perm (Fin 3))
    (h0 : t n r (σ 0) = 0) : d n (t n r (σ 1)) * d n (t n r (σ 2)) = 0 := by
  have hd : d n (2 * n) = 0 := by
    unfold d
    rw [if_neg (by omega), Nat.div_eq_of_lt (by omega)]
  have key : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → t n r a = 0 →
      d n (t n r b) * d n (t n r c) = 0 := by
    intro a b c hab hbc hac ha
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [t]
  exact key _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) h0

-- Every positive r: the product of H^1 multiplicities over any permutation is 8.
theorem eight (n r : ℕ) (hn : 2 ≤ n) (hr0 : 0 < r) (hr : r < n) (σ : Equiv.Perm (Fin 3)) :
    ∏ i, h1m n (t n r (σ i)) = 8 := by
  rw [prod_perm]
  obtain ⟨a, b, c⟩ := hval n r hn hr0 hr
  rw [a, b, c]

-- Total: summing over r < n and the six orderings `perms` gives 48(n-1).
theorem total (n : ℕ) (hn : 2 ≤ n) :
    ∑ r ∈ Finset.range n, ∑ k : Fin 6, ∏ i, h1m n (t n r (perms k i))
      = 48 * (n - 1) := by
  have step : ∀ r ∈ Finset.range n, ∑ k : Fin 6, ∏ i, h1m n (t n r (perms k i))
      = 6 * (h1m n r * h1m n (r + n) * h1m n (r + 2 * n)) := by
    intro r _
    rw [Finset.sum_congr rfl (fun k _ => prod_perm n r (h1m n) (perms k))]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl step]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h0 : h1m (k + 1) 0 = 0 := by simp [h1m]
  simp only [h0, zero_mul, mul_zero, add_zero]
  have hrest : ∀ i ∈ Finset.range k,
      6 * (h1m (k + 1) (i + 1) * h1m (k + 1) (i + 1 + (k + 1))
        * h1m (k + 1) (i + 1 + 2 * (k + 1))) = 48 := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨a, b, c⟩ := hval (k + 1) (i + 1) hn (by omega) (by omega)
    rw [a, b, c]
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

end SpacedResidue

#print axioms SpacedResidue.no_two_zeros
#print axioms SpacedResidue.dprime_prod
#print axioms SpacedResidue.zero_coord
#print axioms SpacedResidue.eight
#print axioms SpacedResidue.total
