import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QRankEntropy

open Finset

/-- `∑_{J=1}^{n} log(1+1/J) = log(n+1)`. -/
lemma sum_log_succ (n : ℕ) :
    ∑ J ∈ Finset.Ico 1 (n + 1), Real.log (1 + 1 / (J : ℝ)) = Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by
      have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
    have h2 : (0 : ℝ) < 1 + 1 / ((n + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by
        apply div_pos one_pos
        exact_mod_cast Nat.succ_pos n
      linarith
    rw [← Real.log_mul hn.ne' h2.ne']
    congr 1
    push_cast
    rw [mul_add, mul_one, mul_one_div_cancel hn.ne']

lemma sum_log (k : ℕ) (hk : 1 ≤ k) :
    ∑ J ∈ Finset.Ico 1 k, Real.log (1 + 1 / (J : ℝ)) = Real.log (k : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [sum_log_succ, Nat.cast_succ]

lemma log_ite (k d : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    Real.log (k : ℝ) =
      ∑ J ∈ Finset.Ico 1 d, (if J < k then Real.log (1 + 1 / (J : ℝ)) else 0) := by
  rw [← Finset.sum_filter, ← sum_log k hk1]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext J
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor <;> intro h <;> omega

/-- Exact finite telescoping identity: `E log r = ∑_{J=1}^{d-1} Pr(r > J) log(1+1/J)`. -/
theorem telescope {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (r : Ω → ℕ) (d : ℕ)
    (hr1 : ∀ ω, 1 ≤ r ω) (hrd : ∀ ω, r ω ≤ d) :
    ∑ ω, P ω * Real.log (r ω : ℝ) =
      ∑ J ∈ Finset.Ico 1 d,
        (∑ ω ∈ Finset.univ.filter (fun ω => J < r ω), P ω) * Real.log (1 + 1 / (J : ℝ)) := by
  calc ∑ ω, P ω * Real.log (r ω : ℝ)
      = ∑ ω, ∑ J ∈ Finset.Ico 1 d,
          (if J < r ω then P ω * Real.log (1 + 1 / (J : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [log_ite (r ω) d (hr1 ω) (hrd ω), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro J _
        split_ifs <;> simp
    _ = ∑ J ∈ Finset.Ico 1 d, ∑ ω,
          (if J < r ω then P ω * Real.log (1 + 1 / (J : ℝ)) else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro J _
        rw [Finset.sum_mul, Finset.sum_filter]

/-- `log(1+1/J) ≤ 1/J` and `0 ≤ log(1+1/J)` for `J ≥ 1`. -/
lemma log_bounds (J : ℕ) (hJ : 1 ≤ J) :
    0 ≤ Real.log (1 + 1 / (J : ℝ)) ∧ Real.log (1 + 1 / (J : ℝ)) ≤ 1 / (J : ℝ) := by
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hinv : (0 : ℝ) < 1 / (J : ℝ) := div_pos one_pos hJpos
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (J : ℝ) by linarith)
  linarith

/-- Scope: finite rank entropy bound. For a finite probability space with
ranks `1 ≤ r ≤ d`, posteriors `0 < a ≤ 1/r`, and list estimates
`Pr(r ≤ J) ≤ (1 + c β_J) g` for `1 ≤ J < d`, we get
`∑ P (-log a) ≥ (1-g) log d - c ∑_{1≤J<d} β_J / J`. The case `d = 1` is included. -/
theorem rank_entropy_bound {Ω : Type*} [Fintype Ω] (P a : Ω → ℝ) (r : Ω → ℕ) (d : ℕ)
    (β : ℕ → ℝ) (c g : ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hsum : ∑ ω, P ω = 1)
    (hr1 : ∀ ω, 1 ≤ r ω) (hrd : ∀ ω, r ω ≤ d)
    (ha0 : ∀ ω, 0 < a ω) (ha : ∀ ω, a ω ≤ 1 / (r ω : ℝ))
    (hc : 0 ≤ c) (hβ : ∀ J, 0 ≤ β J) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hlist : ∀ J, 1 ≤ J → J < d →
      ∑ ω ∈ Finset.univ.filter (fun ω => r ω ≤ J), P ω ≤ (1 + c * β J) * g) :
    (1 - g) * Real.log (d : ℝ) - c * ∑ J ∈ Finset.Ico 1 d, β J / (J : ℝ)
      ≤ ∑ ω, P ω * (-Real.log (a ω)) := by
  have hd : 1 ≤ d := by
    by_contra hcon
    have hf : ∀ ω, False := fun ω => by
      have := hr1 ω; have := hrd ω; omega
    have h0 : ∑ ω, P ω = 0 := Finset.sum_eq_zero (fun ω _ => (hf ω).elim)
    linarith
  -- Step 1: -log a ≥ log r
  have step1 : ∑ ω, P ω * Real.log (r ω : ℝ) ≤ ∑ ω, P ω * (-Real.log (a ω)) := by
    apply Finset.sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (hP ω)
    have h := Real.log_le_log (ha0 ω) (ha ω)
    rw [one_div, Real.log_inv] at h
    linarith
  -- Step 2: telescoping
  have step2 := telescope P r d hr1 hrd
  -- Step 3: complement
  have hcompl : ∀ J : ℕ,
      ∑ ω ∈ Finset.univ.filter (fun ω => J < r ω), P ω
        + ∑ ω ∈ Finset.univ.filter (fun ω => r ω ≤ J), P ω = 1 := by
    intro J
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : J < r ω
    · simp [h, show ¬ r ω ≤ J by omega]
    · simp [h, show r ω ≤ J by omega]
  -- Step 4: termwise bound
  have key : ∑ J ∈ Finset.Ico 1 d,
      ((1 - g) * Real.log (1 + 1 / (J : ℝ)) - c * β J / (J : ℝ))
      ≤ ∑ J ∈ Finset.Ico 1 d,
        (∑ ω ∈ Finset.univ.filter (fun ω => J < r ω), P ω) * Real.log (1 + 1 / (J : ℝ)) := by
    apply Finset.sum_le_sum
    intro J hJ
    rw [Finset.mem_Ico] at hJ
    obtain ⟨hJ1, hJd⟩ := hJ
    obtain ⟨hL0, hL1⟩ := log_bounds J hJ1
    have hQ : 1 - (1 + c * β J) * g ≤
        ∑ ω ∈ Finset.univ.filter (fun ω => J < r ω), P ω := by
      have := hcompl J
      have := hlist J hJ1 hJd
      linarith
    have h1 := mul_le_mul_of_nonneg_right hQ hL0
    have h2 : g * Real.log (1 + 1 / (J : ℝ)) ≤ 1 / (J : ℝ) := by
      have : 0 ≤ (1 - g) * Real.log (1 + 1 / (J : ℝ)) := mul_nonneg (by linarith) hL0
      linarith
    have h3 : c * β J * (g * Real.log (1 + 1 / (J : ℝ))) ≤ c * β J / (J : ℝ) := by
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc (hβ J))
      calc c * β J * (g * Real.log (1 + 1 / (J : ℝ)))
          ≤ c * β J * (1 / (J : ℝ)) := h4
        _ = c * β J / (J : ℝ) := by ring
    linarith
  have e1 : ∑ J ∈ Finset.Ico 1 d, (1 - g) * Real.log (1 + 1 / (J : ℝ))
      = (1 - g) * Real.log (d : ℝ) := by
    rw [← Finset.mul_sum, sum_log d hd]
  have e2 : ∑ J ∈ Finset.Ico 1 d, c * β J / (J : ℝ)
      = c * ∑ J ∈ Finset.Ico 1 d, β J / (J : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    ring
  rw [Finset.sum_sub_distrib, e1, e2] at key
  linarith

end QRankEntropy

-- Scope: finite telescoping identity for E log r.
#print axioms QRankEntropy.telescope
-- Scope: full finite rank entropy bound (includes d = 1).
#print axioms QRankEntropy.rank_entropy_bound
