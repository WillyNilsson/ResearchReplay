import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# SuffixDrift

Formalization of the drift step of §7 ("Completing the estimate").

The asymptotic inputs of the paper (the estimate
`n (w_{n+1} - w_n) ≥ 12/53 w_n - 64/53 M η - o(1)`, boundedness of `w_n`,
and the lower bound `w_n ≥ d³/3 - o(1)` along a subsequence, together with
`d ≥ 1/2 - M`) are taken as explicit hypotheses, in the `∃ N, ∀ n ≥ N` form.
-/

namespace SuffixDrift

/-- Drift lemma: a sequence bounded above with
`n (w_{n+1} - w_n) ≥ a (w_n - L) - ε` eventually (for every `ε > 0`)
satisfies `limsup w_n ≤ L`.  Proof: blocks `[m, 2m)` each contribute at
least a fixed positive amount, so no harmonic series is needed. -/
theorem drift (w : ℕ → ℝ) (a L : ℝ) (ha : 0 < a) (hbdd : ∃ B, ∀ n, w n ≤ B)
    (hrec : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      a * (w n - L) - ε ≤ (n : ℝ) * (w (n + 1) - w n)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, w n ≤ L + ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := hbdd
  set c := a * ε / 2 with hc
  have hcpos : 0 < c := by
    have := mul_pos ha hε
    linarith
  obtain ⟨N₀, hN₀⟩ := hrec c hcpos
  by_contra hcon
  push_neg at hcon
  obtain ⟨n, hn, hwn⟩ := hcon (N₀ + 1)
  have hn1 : 1 ≤ n := by omega
  have step : ∀ m, n ≤ m → L + ε < w m → c ≤ (m : ℝ) * (w (m + 1) - w m) := by
    intro m hm hw
    have h1 := hN₀ m (by omega)
    have h2 : a * ε < a * (w m - L) := by
      apply mul_lt_mul_of_pos_left _ ha
      linarith
    linarith
  have hpos : ∀ m, n ≤ m → L + ε < w m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hwn
    | succ m hm ih =>
      have h1 := step m hm ih
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans hn1 hm)
      have hm0 : (0 : ℝ) < m := by linarith
      have h0 : 0 ≤ w (m + 1) - w m := by
        by_contra h
        push_neg at h
        have := mul_neg_of_pos_of_neg hm0 h
        linarith
      linarith
  have inc : ∀ m, n ≤ m → 0 ≤ w (m + 1) - w m ∧ c ≤ (m : ℝ) * (w (m + 1) - w m) := by
    intro m hm
    have h1 := step m hm (hpos m hm)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans hn1 hm)
    have hm0 : (0 : ℝ) < m := by linarith
    refine ⟨?_, h1⟩
    by_contra h
    push_neg at h
    have := mul_neg_of_pos_of_neg hm0 h
    linarith
  have block : ∀ m, n ≤ m → ∀ k : ℕ, k ≤ m →
      (k : ℝ) * c ≤ 2 * (m : ℝ) * (w (m + k) - w m) := by
    intro m hm k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      obtain ⟨h0, h1⟩ := inc (m + k) (by omega)
      have hle' : m + k ≤ 2 * m := by omega
      have hle : (m : ℝ) + k ≤ 2 * (m : ℝ) := by exact_mod_cast hle'
      have hmul : ((m : ℝ) + k) * (w (m + k + 1) - w (m + k))
          ≤ 2 * (m : ℝ) * (w (m + k + 1) - w (m + k)) :=
        mul_le_mul_of_nonneg_right hle h0
      have e : m + (k + 1) = m + k + 1 := by omega
      rw [e]
      have key : 2 * (m : ℝ) * (w (m + k + 1) - w m)
          = 2 * (m : ℝ) * (w (m + k + 1) - w (m + k))
            + 2 * (m : ℝ) * (w (m + k) - w m) := by ring
      push_cast at h1 ⊢
      linarith
  have dbl : ∀ m, n ≤ m → w m + c / 2 ≤ w (2 * m) := by
    intro m hm
    have h := block m hm m le_rfl
    have e : m + m = 2 * m := by omega
    rw [e] at h
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans hn1 hm)
    by_contra hc'
    push_neg at hc'
    have hlt : w (2 * m) - w m < c / 2 := by linarith
    have := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * m)
    linarith
  have iter : ∀ j : ℕ, w n + (j : ℝ) * (c / 2) ≤ w (2 ^ j * n) ∧ n ≤ 2 ^ j * n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih
      have e : 2 ^ (j + 1) * n = 2 * (2 ^ j * n) := by ring
      rw [e]
      refine ⟨?_, by omega⟩
      have := dbl _ h2
      push_cast
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((B - w n) * (2 / c))
  have hc2 : (0 : ℝ) < c / 2 := by linarith
  have hc0 : c ≠ 0 := ne_of_gt hcpos
  have h1 := mul_lt_mul_of_pos_right hj hc2
  have hone : (2 / c) * (c / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm (2 : ℝ) c]
    exact div_self (mul_ne_zero hc0 two_ne_zero)
  rw [mul_assoc, hone, mul_one] at h1
  have h2 := (iter j).1
  have h3 := hB (2 ^ j * n)
  linarith

/-- Specialization (10): with `a = 12/53` and the constant `64/53 · M η`,
one gets `limsup w_n ≤ 16/3 · M η`. -/
theorem limsup_bound (w : ℕ → ℝ) (M η : ℝ) (hbdd : ∃ B, ∀ n, w n ≤ B)
    (hrec : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      12 / 53 * w n - 64 / 53 * M * η - ε ≤ (n : ℝ) * (w (n + 1) - w n)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, w n ≤ 16 / 3 * M * η + ε := by
  intro ε hε
  refine drift w (12 / 53) (16 / 3 * M * η) (by norm_num) hbdd ?_ ε hε
  intro δ hδ
  obtain ⟨N, hN⟩ := hrec δ hδ
  exact ⟨N, fun n hn => by have := hN n hn; linarith⟩

/-- Final step of §7: with `η = max 0 (M - 1/2)`, the drift estimate,
a subsequence along which `w_n ≥ d³/3 - o(1)`, `d ≥ 0` and `d ≥ 1/2 - M`,
we get `M ≥ 1/2` and `M ≥ (1 + √(1 + d³))/4`. -/
theorem M_bounds (w : ℕ → ℝ) (M d : ℝ) (hd0 : 0 ≤ d) (hd : 1 / 2 - M ≤ d)
    (hbdd : ∃ B, ∀ n, w n ≤ B)
    (hrec : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      12 / 53 * w n - 64 / 53 * M * max 0 (M - 1 / 2) - ε
        ≤ (n : ℝ) * (w (n + 1) - w n))
    (hlow : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, d ^ 3 / 3 - ε ≤ w n) :
    1 / 2 ≤ M ∧ (1 + Real.sqrt (1 + d ^ 3)) / 4 ≤ M := by
  have key : d ^ 3 ≤ 16 * M * max 0 (M - 1 / 2) := by
    by_contra h
    push_neg at h
    have hδ : 0 < (d ^ 3 - 16 * M * max 0 (M - 1 / 2)) / 12 := by linarith
    obtain ⟨N, hN⟩ := limsup_bound w M (max 0 (M - 1 / 2)) hbdd hrec _ hδ
    obtain ⟨n, hn, hwn⟩ := hlow _ hδ N
    have := hN n hn
    linarith
  have hM : 1 / 2 ≤ M := by
    by_contra h
    push_neg at h
    have hη : max 0 (M - 1 / 2) = 0 := max_eq_left (by linarith)
    rw [hη] at key
    have hdpos : 0 < d := by linarith
    have := pow_pos hdpos 3
    linarith
  refine ⟨hM, ?_⟩
  have hη : max 0 (M - 1 / 2) = M - 1 / 2 := max_eq_right (by linarith)
  rw [hη] at key
  have h4 : 0 ≤ 4 * M - 1 := by linarith
  have hs : Real.sqrt (1 + d ^ 3) ≤ Real.sqrt ((4 * M - 1) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_sq h4] at hs
  linarith

-- Scope: drift lemma (bounded-above sequence with eventual drift inequality has limsup ≤ L).
#print axioms SuffixDrift.drift
-- Scope: specialization (10), limsup w_n ≤ 16/3 · M η.
#print axioms SuffixDrift.limsup_bound
-- Scope: M ≥ 1/2 and M ≥ (1 + √(1+d³))/4 from the hypotheses of §7.
#print axioms SuffixDrift.M_bounds

end SuffixDrift
