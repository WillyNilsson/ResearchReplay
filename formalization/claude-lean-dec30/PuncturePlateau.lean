import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PuncturePlateau

The finite combinatorial content of the plateau argument. A chain is a function
`L : ℕ → α` of which only the indices `0, …, N-1` are relevant. The results hold for
any type `α`. In particular they hold for a decreasing chain of submodules or for
elements of a partial order. Monotonicity of the chain itself is never used, so it is
not assumed.
-/

namespace PuncturePlateau

/-- Number of strict changes `L x ≠ L (x+1)` with `x < k`. -/
def changeCount {α : Type*} [DecidableEq α] (L : ℕ → α) (k : ℕ) : ℕ :=
  ∑ x ∈ Finset.range k, if L x ≠ L (x + 1) then 1 else 0

lemma changeCount_zero {α : Type*} [DecidableEq α] (L : ℕ → α) :
    changeCount L 0 = 0 := by
  simp [changeCount]

lemma changeCount_succ {α : Type*} [DecidableEq α] (L : ℕ → α) (k : ℕ) :
    changeCount L (k + 1) = changeCount L k + (if L k ≠ L (k + 1) then 1 else 0) := by
  unfold changeCount
  rw [Finset.sum_range_succ]

lemma card_eq_changeCount {α : Type*} [DecidableEq α] (L : ℕ → α) (n : ℕ) :
    ((Finset.range n).filter (fun k => L k ≠ L (k + 1))).card = changeCount L n := by
  unfold changeCount
  rw [Finset.card_filter]

/-- Scope: the sharp plateau bound. Let `ℓ` be nondecreasing along the chain
`L 0, …, L (N-1)` and increase by at least one at every strict change. Suppose
`r ≥ 2` and no `r` consecutive terms are equal. Then `N ≤ (r-1)(1 + ℓ(N-1) - ℓ(0))`.
The boundary cases `N = 1` and `r = 2` are included. -/
theorem plateau_bound {α : Type*} (L : ℕ → α) (ℓ : ℕ → ℕ) (N r : ℕ)
    (hN : 1 ≤ N) (hr : 2 ≤ r)
    (hmono : ∀ i, i + 1 < N → ℓ i ≤ ℓ (i + 1))
    (hjump : ∀ i, i + 1 < N → L i ≠ L (i + 1) → ℓ i + 1 ≤ ℓ (i + 1))
    (hnoplat : ∀ i, i + r ≤ N → ∃ j, i ≤ j ∧ j + 1 < i + r ∧ L j ≠ L (j + 1)) :
    N ≤ (r - 1) * (1 + ℓ (N - 1) - ℓ 0) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have mono : ∀ d a, a + d < N → ℓ a ≤ ℓ (a + d) := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a h
      have h1 := ih a (by omega)
      have h2 := hmono (a + d) (by omega)
      have e : a + (d + 1) = a + d + 1 := by omega
      rw [e]; omega
  have mono' : ∀ a b, a ≤ b → b < N → ℓ a ≤ ℓ b := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact mono d a hb
  have jump : ∀ a j b, a ≤ j → j + 1 ≤ b → b < N → L j ≠ L (j + 1) → ℓ a + 1 ≤ ℓ b := by
    intro a j b haj hjb hb hne
    have h1 := mono' a j haj (by omega)
    have h2 := hjump j (by omega) hne
    have h3 := mono' (j + 1) b hjb hb
    omega
  have claim : ∀ j, j < N → j + 1 + s * ℓ 0 ≤ s * (1 + ℓ j) := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih hj
    by_cases hjs : j < s
    · have h1 : s * ℓ 0 ≤ s * ℓ j := Nat.mul_le_mul (le_refl s) (mono' 0 j (Nat.zero_le _) hj)
      have h2 : s * (1 + ℓ j) = s + s * ℓ j := by ring
      have h3 : j + 1 ≤ s := hjs
      linarith
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + s := ⟨j - s, by omega⟩
      obtain ⟨j', h1, h2, hne⟩ := hnoplat i (by omega)
      have hjmp := jump i j' (i + s) h1 (by omega) hj hne
      have hih := ih i (by omega) (by omega)
      have h3 : s * (ℓ i + 1) ≤ s * ℓ (i + s) := Nat.mul_le_mul (le_refl s) hjmp
      have e1 : s * (ℓ i + 1) = s * ℓ i + s := by ring
      have e2 : s * (1 + ℓ i) = s + s * ℓ i := by ring
      have e3 : s * (1 + ℓ (i + s)) = s + s * ℓ (i + s) := by ring
      linarith
  have key := claim (N - 1) (by omega)
  have hle := mono' 0 (N - 1) (Nat.zero_le _) (by omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  have e1 : s + 1 - 1 = s := by omega
  have e2 : 1 + ℓ (N - 1) - ℓ 0 = 1 + t := by omega
  rw [e1, e2]
  rw [ht] at key
  have e3 : N - 1 + 1 = N := by omega
  rw [e3] at key
  have e4 : s * (1 + (ℓ 0 + t)) = s * ℓ 0 + s * (1 + t) := by ring
  rw [e4] at key
  linarith

/-- Scope: the converse. Let `D` be the number of indices `k < N-1` with
`L k ≠ L (k+1)`. Then there is a constant interval `[i, i+m)` inside `[0, N)` with
`N ≤ (D+1)·m`, which is equivalent to `m ≥ ⌈N/(D+1)⌉`. -/
theorem plateau_exists {α : Type*} [DecidableEq α] (L : ℕ → α) (N D : ℕ)
    (hD : D = ((Finset.range (N - 1)).filter (fun k => L k ≠ L (k + 1))).card) :
    ∃ i m, i + m ≤ N ∧ N ≤ (D + 1) * m ∧
      ∀ j, i ≤ j → j + 1 < i + m → L j = L (j + 1) := by
  have hD' : D = changeCount L (N - 1) := by rw [hD, card_eq_changeCount]
  have hl0 := changeCount_zero L
  have hmono : ∀ k, k + 1 < N → changeCount L k ≤ changeCount L (k + 1) := by
    intro k _
    rw [changeCount_succ]
    exact Nat.le_add_right _ _
  have hjump : ∀ k, k + 1 < N → L k ≠ L (k + 1) →
      changeCount L k + 1 ≤ changeCount L (k + 1) := by
    intro k _ hne
    have h := changeCount_succ L k
    rw [if_pos hne] at h
    omega
  by_cases hN0 : N = 0
  · exact ⟨0, 0, by omega, by rw [hN0]; exact Nat.zero_le _, fun j h1 h2 => by omega⟩
  have hex : ∃ m, N ≤ (D + 1) * m := by
    refine ⟨N, ?_⟩
    have h0 : 0 ≤ D * N := Nat.zero_le _
    have e : (D + 1) * N = D * N + N := by ring
    linarith
  classical
  obtain ⟨m0, hm0, hmin⟩ : ∃ m0, N ≤ (D + 1) * m0 ∧ ∀ m < m0, ¬ N ≤ (D + 1) * m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m h => Nat.find_min hex h⟩
  rcases m0 with _ | _ | s
  · rw [Nat.mul_zero] at hm0; omega
  · refine ⟨0, 1, by omega, by simpa using hm0, ?_⟩
    intro j h1 h2; omega
  · by_cases hint : ∃ i, i + (s + 1 + 1) ≤ N ∧
        ∀ j, i ≤ j → j + 1 < i + (s + 1 + 1) → L j = L (j + 1)
    · obtain ⟨i, hi, hc⟩ := hint
      exact ⟨i, s + 1 + 1, hi, hm0, hc⟩
    · have hnoplat : ∀ i, i + (s + 1 + 1) ≤ N →
          ∃ j, i ≤ j ∧ j + 1 < i + (s + 1 + 1) ∧ L j ≠ L (j + 1) := by
        intro i hi
        by_contra hne
        apply hint
        refine ⟨i, hi, ?_⟩
        intro j h1 h2
        by_contra h3
        exact hne ⟨j, h1, h2, h3⟩
      have hb := plateau_bound L (changeCount L) N (s + 1 + 1) (by omega) (by omega)
        hmono hjump hnoplat
      rw [hl0, ← hD', show s + 1 + 1 - 1 = s + 1 by omega,
        show 1 + D - 0 = D + 1 by omega, Nat.mul_comm] at hb
      exact absurd hb (hmin (s + 1) (by omega))

/-- Scope: the same converse with the ceiling written explicitly as
`⌈N/(D+1)⌉ = (N + D) / (D + 1)` in natural-number division. -/
theorem plateau_exists_ceil {α : Type*} [DecidableEq α] (L : ℕ → α) (N D : ℕ)
    (hD : D = ((Finset.range (N - 1)).filter (fun k => L k ≠ L (k + 1))).card) :
    ∃ i m, i + m ≤ N ∧ (N + D) / (D + 1) ≤ m ∧
      ∀ j, i ≤ j → j + 1 < i + m → L j = L (j + 1) := by
  obtain ⟨i, m, h1, h2, h3⟩ := plateau_exists L N D hD
  refine ⟨i, m, h1, ?_, h3⟩
  have e : (m + 1) * (D + 1) = (D + 1) * m + D + 1 := by ring
  have hlt : N + D < (m + 1) * (D + 1) := by
    rw [e]; omega
  have hpos : 0 < D + 1 := by omega
  have hdiv : (N + D) / (D + 1) < m + 1 := (Nat.div_lt_iff_lt_mul hpos).2 hlt
  omega

end PuncturePlateau

#print axioms PuncturePlateau.plateau_bound
#print axioms PuncturePlateau.plateau_exists
#print axioms PuncturePlateau.plateau_exists_ceil
