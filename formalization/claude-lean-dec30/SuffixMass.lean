import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SuffixMass

Finite (integration-free) version of the lower estimate for `W_n = ∑_{i<n} S_i`
from §7.

Hypotheses: `D (i+1) ≤ D i + i + 1`, `S i ≥ 0`, `D i ^ 2 ≤ (i+1) * S i`.

Conclusion: `W_n ≥ max(0, D_n - n)^3 / (3 n^2)` for every `n ≥ 1` with
`D_n ≤ n^2`. Only the upper side condition `D_n ≤ n^2` is used. The lower
condition `0 ≤ D_n` is not needed. The upper condition cannot be dropped:
constant huge `D` gives a counterexample.

Method: the ramp `r_i = max(0, D_n - (n-i) n)` satisfies `r_i ≤ D_i` whenever
`r_i > 0`, so `r_i^2 ≤ n S_i`. Moreover `r_i ≤ r_{i+1} ≤ r_i + n` and `r_0 = 0`,
so the cubes telescope.
-/

namespace SuffixMass

open Finset

/-- The positive ramp `r_i = max(0, x - (n - i) n)`. -/
noncomputable def ramp (n : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  max 0 (x - ((n : ℝ) - i) * n)

lemma growth (D : ℕ → ℝ) (hD : ∀ i, D (i + 1) ≤ D i + i + 1) (i : ℕ) :
    ∀ k : ℕ, D (i + k) ≤ D i + (k : ℝ) * ((i : ℝ) + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hD (i + k)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    show D (i + k + 1) ≤ _
    push_cast at h1 ⊢
    nlinarith

lemma lower_Di (D : ℕ → ℝ) (hD : ∀ i, D (i + 1) ≤ D i + i + 1) {i n : ℕ}
    (h : i ≤ n) : D n - ((n : ℝ) - i) * n ≤ D i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := growth D hD i k
  push_cast
  linarith

lemma ramp_nonneg (n : ℕ) (x : ℝ) (i : ℕ) : 0 ≤ ramp n x i := by
  unfold ramp
  exact le_max_left _ _

lemma ramp_mono (n : ℕ) (x : ℝ) (i : ℕ) : ramp n x i ≤ ramp n x (i + 1) := by
  unfold ramp
  apply max_le_max le_rfl
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

lemma ramp_step (n : ℕ) (x : ℝ) (i : ℕ) :
    ramp n x (i + 1) - ramp n x i ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (0 : ℝ) ≤ ramp n x i := ramp_nonneg n x i
  have h2 : x - ((n : ℝ) - i) * n ≤ ramp n x i := by
    unfold ramp
    exact le_max_right _ _
  have h3 : ramp n x (i + 1) ≤ n + ramp n x i := by
    show max 0 (x - ((n : ℝ) - ((i + 1 : ℕ) : ℝ)) * n) ≤ n + ramp n x i
    apply max_le
    · linarith
    · push_cast
      linarith
  linarith

lemma cube_step {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : b - a ≤ c) :
    b ^ 3 - a ^ 3 ≤ 3 * c * b ^ 2 := by
  have hb : 0 ≤ b := le_trans ha hab
  have e : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) := by ring
  have q1 : a * a ≤ b * b := mul_le_mul hab hab ha hb
  have q2 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb
  have h1 : b ^ 2 + a * b + a ^ 2 ≤ 3 * b ^ 2 := by nlinarith
  have h2 : 0 ≤ b - a := by linarith
  have h4 : 0 ≤ 3 * b ^ 2 := by nlinarith [sq_nonneg b]
  rw [e]
  calc (b - a) * (b ^ 2 + a * b + a ^ 2) ≤ (b - a) * (3 * b ^ 2) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ ≤ c * (3 * b ^ 2) := mul_le_mul_of_nonneg_right hc h4
    _ = 3 * c * b ^ 2 := by ring

lemma telescope (n : ℕ) (x : ℝ) : ∀ m : ℕ,
    ramp n x m ^ 3 - ramp n x 0 ^ 3 ≤
      3 * n * ∑ i ∈ Finset.range m, ramp n x (i + 1) ^ 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hs := cube_step (ramp_nonneg n x m) (ramp_mono n x m) (ramp_step n x m)
    linarith

/-- Scope: main finite estimate `W_n ≥ max(0, D_n - n)^3 / (3 n^2)` for every
`n ≥ 1` with `D_n ≤ n^2`, under the §7 growth and Cauchy–Schwarz hypotheses.
No integration is used. -/
theorem suffix_mass_lower (n : ℕ) (hn : 1 ≤ n) (D S : ℕ → ℝ)
    (hD : ∀ i, D (i + 1) ≤ D i + i + 1) (hS : ∀ i, 0 ≤ S i)
    (hC : ∀ i, D i ^ 2 ≤ ((i : ℝ) + 1) * S i) (hDn : D n ≤ (n : ℝ) ^ 2) :
    (max 0 (D n - n)) ^ 3 / (3 * (n : ℝ) ^ 2) ≤ ∑ i ∈ Finset.range n, S i := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm : (n : ℝ) = m + 1 := by rw [hm]; push_cast; ring
  -- termwise comparison r_i^2 ≤ n S_i
  have hterm : ∀ i ∈ Finset.range n, ramp n (D n) i ^ 2 ≤ (n : ℝ) * S i := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hle : D n - ((n : ℝ) - i) * n ≤ D i := lower_Di D hD (le_of_lt hi')
    have hcast : ((i : ℝ) + 1) ≤ (n : ℝ) := by
      have : i + 1 ≤ n := hi'
      exact_mod_cast this
    have h1 : ramp n (D n) i ^ 2 ≤ D i ^ 2 := by
      unfold ramp
      rcases le_total (D n - ((n : ℝ) - i) * n) 0 with h | h
      · rw [max_eq_left h]
        nlinarith [sq_nonneg (D i)]
      · rw [max_eq_right h]
        nlinarith [mul_le_mul hle hle h (le_trans h hle)]
    have h2 : ((i : ℝ) + 1) * S i ≤ (n : ℝ) * S i :=
      mul_le_mul_of_nonneg_right hcast (hS i)
    linarith [hC i]
  have hsquares : ∑ i ∈ Finset.range n, ramp n (D n) i ^ 2 ≤
      (n : ℝ) * ∑ i ∈ Finset.range n, S i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsum : ∑ i ∈ Finset.range m, ramp n (D n) (i + 1) ^ 2 ≤
      ∑ i ∈ Finset.range n, ramp n (D n) i ^ 2 := by
    rw [hm, Finset.sum_range_succ']
    have : 0 ≤ ramp (m + 1) (D (m + 1)) 0 ^ 2 := sq_nonneg _
    linarith
  have htel := telescope n (D n) m
  have hr0 : ramp n (D n) 0 = 0 := by
    unfold ramp
    apply max_eq_left
    have e : ((n : ℝ) - ((0 : ℕ) : ℝ)) * n = (n : ℝ) ^ 2 := by push_cast; ring
    rw [e]
    linarith
  have hr03 : ramp n (D n) 0 ^ 3 = 0 := by rw [hr0]; ring
  have hrm : ramp n (D n) m = max 0 (D n - n) := by
    unfold ramp
    congr 1
    rw [hnm]
    ring
  have h3n : (0 : ℝ) ≤ 3 * n := by linarith
  have hA := mul_le_mul_of_nonneg_left hsum h3n
  have hB := mul_le_mul_of_nonneg_left hsquares h3n
  have key : max 0 (D n - n) ^ 3 ≤ 3 * n * (n * ∑ i ∈ Finset.range n, S i) := by
    rw [← hrm]
    linarith
  have hpos : (0 : ℝ) < 3 * (n : ℝ) ^ 2 := by
    have := pow_pos hnpos 2
    linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- Scope: normalized form `w_n = W_n / n^4 ≥ max(0, D_n/n^2 - 1/n)^3 / 3`
(for `D_n ≤ n^2`), the finite counterpart of
`w_n ≥ (1/n) ∑ max(0, D_n/n^2 - 1 + i/n)^2`. -/
theorem suffix_mass_normalized (n : ℕ) (hn : 1 ≤ n) (D S : ℕ → ℝ)
    (hD : ∀ i, D (i + 1) ≤ D i + i + 1) (hS : ∀ i, 0 ≤ S i)
    (hC : ∀ i, D i ^ 2 ≤ ((i : ℝ) + 1) * S i) (hDn : D n ≤ (n : ℝ) ^ 2) :
    max 0 (D n / (n : ℝ) ^ 2 - 1 / n) ^ 3 / 3 ≤
      (∑ i ∈ Finset.range n, S i) / (n : ℝ) ^ 4 := by
  have h := suffix_mass_lower n hn D S hD hS hC hDn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hnpos 2
  have hmax : max 0 (D n / (n : ℝ) ^ 2 - 1 / n) = max 0 (D n - n) / (n : ℝ) ^ 2 := by
    rw [← max_div_div_right hn2.le, zero_div]
    congr 1
    field_simp
  rw [hmax]
  have e2 : (max 0 (D n - n) / (n : ℝ) ^ 2) ^ 3 / 3 =
      (max 0 (D n - n) ^ 3 / (3 * (n : ℝ) ^ 2)) / (n : ℝ) ^ 4 := by
    field_simp
  rw [e2]
  have hp : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos hnpos 4
  exact (div_le_div_iff_of_pos_right hp).mpr h

/-- Scope: finite substitute for the subsequence-limit consequence. If
`δ ≤ D_n/n^2 ≤ 1`, then `w_n ≥ max(0, δ - 1/n)^3/3`. Along a subsequence with
`D_n/n^2 → d`, taking `δ = d - ε` gives `liminf w_n ≥ d^3/3`. The limit passage
itself is not formalized here. -/
theorem suffix_mass_threshold (n : ℕ) (hn : 1 ≤ n) (D S : ℕ → ℝ)
    (hD : ∀ i, D (i + 1) ≤ D i + i + 1) (hS : ∀ i, 0 ≤ S i)
    (hC : ∀ i, D i ^ 2 ≤ ((i : ℝ) + 1) * S i) (hDn : D n ≤ (n : ℝ) ^ 2) (δ : ℝ)
    (hδ : δ ≤ D n / (n : ℝ) ^ 2) :
    max 0 (δ - 1 / n) ^ 3 / 3 ≤ (∑ i ∈ Finset.range n, S i) / (n : ℝ) ^ 4 := by
  have h := suffix_mass_normalized n hn D S hD hS hC hDn
  have hm : max 0 (δ - 1 / n) ≤ max 0 (D n / (n : ℝ) ^ 2 - 1 / n) :=
    max_le_max le_rfl (by linarith)
  have h0 : 0 ≤ max 0 (δ - 1 / (n : ℝ)) := le_max_left _ _
  have h1 := mul_le_mul hm hm h0 (le_trans h0 hm)
  have h2 := mul_le_mul h1 hm h0 (mul_nonneg (le_trans h0 hm) (le_trans h0 hm))
  have hp : max 0 (δ - 1 / (n : ℝ)) ^ 3 ≤ max 0 (D n / (n : ℝ) ^ 2 - 1 / n) ^ 3 := by
    nlinarith
  linarith

end SuffixMass

#print axioms SuffixMass.suffix_mass_lower
#print axioms SuffixMass.suffix_mass_normalized
#print axioms SuffixMass.suffix_mass_threshold
