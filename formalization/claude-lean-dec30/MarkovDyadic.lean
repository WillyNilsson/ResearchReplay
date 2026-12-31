import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MarkovDyadic

Finite version of the adjacent-block dyadic bound (comparison of adjacent blocks).

* `det_ineq`: for `0 ≤ A, B ≤ 1` and `(A+B)/2 ≤ C ≤ 1`,
  `(A-B)^2 ≤ 4(A²-C²) + 2(B²-A²) + 8(C-(A+B)/2)`.
* We work in a finite probability space `(Ω, p)`. Level `n` corresponds to
  the block size `m = 2^n`. The random variables `A0 n = A_0(2^n)` and
  `A1 n = A_1(2^n)` are the averages on adjacent blocks, valued in `[0,1]`.
* The following inputs of the manuscript are isolated as explicit hypotheses.
  - Pointwise monotone replacement:
    `(A0 n + A1 n)/2 ≤ A0 (n+1)`.
    This holds because `u(m) ≤ u(2m)` and `A0(2m)` averages `u(2m)` over `[0,2m)`.
  - Shift estimate: `E[A1 n ^2] ≤ E[A0 n ^2] + 2^n ε`.
  - Translated monotone estimate:
    `E[A0(n+1) - (A0 n + A1 n)/2] ≤ d(n+1) - d n + 2·2^n ε`.
    Here `d n = E u_0(2^n) ∈ [0,1]`, so these terms telescope.
* `telescope` gives an explicit telescoping bound. `dyadic_finite` shows that the
  sum over levels is at most `30` whenever `2^h ε ≤ 1`, independent of `h`.
-/

namespace MarkovDyadic

open Finset

/-- Expectation in a finite probability space with weights `p`. -/
noncomputable def E {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * f ω

section Expectation

variable {Ω : Type*} [Fintype Ω]

lemma E_comb (p f g k : Ω → ℝ) (a b c : ℝ) :
    E p (fun ω => a * f ω + b * g ω + c * k ω)
      = a * E p f + b * E p g + c * E p k := by
  unfold E
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun ω _ => by ring)

lemma E_sub (p f g : Ω → ℝ) :
    E p (fun ω => f ω - g ω) = E p f - E p g := by
  unfold E
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun ω _ => by ring)

lemma E_le_one (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (f : Ω → ℝ) (hf : ∀ ω, f ω ≤ 1) : E p f ≤ 1 := by
  unfold E
  calc ∑ ω, p ω * f ω ≤ ∑ ω, p ω * 1 :=
        Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hf ω) (hp ω))
    _ = 1 := by simp [hp1]

lemma E_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ E p f := by
  unfold E
  exact Finset.sum_nonneg (fun ω _ => mul_nonneg (hp ω) (hf ω))

end Expectation

/-- Deterministic parallelogram inequality. -/
theorem det_ineq (A B C : ℝ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : (A + B) / 2 ≤ C) (hC1 : C ≤ 1) :
    (A - B) ^ 2 ≤ 4 * (A ^ 2 - C ^ 2) + 2 * (B ^ 2 - A ^ 2) + 8 * (C - (A + B) / 2) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ 2 - C - (A + B) / 2 by linarith)]

lemma geom (ε : ℝ) (h : ℕ) :
    (∑ n ∈ Finset.range h, (2:ℝ) ^ n * ε) + ε = (2:ℝ) ^ h * ε := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

section Main

variable {Ω : Type*} [Fintype Ω]

/-- One level: expectation of the deterministic inequality. -/
theorem level_bound (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (A0 A1 : ℕ → Ω → ℝ)
    (hA0 : ∀ n ω, 0 ≤ A0 n ω ∧ A0 n ω ≤ 1)
    (hA1 : ∀ n ω, 0 ≤ A1 n ω ∧ A1 n ω ≤ 1)
    (hmono : ∀ n ω, (A0 n ω + A1 n ω) / 2 ≤ A0 (n + 1) ω) (n : ℕ) :
    E p (fun ω => (A0 n ω - A1 n ω) ^ 2)
      ≤ 4 * (E p (fun ω => A0 n ω ^ 2) - E p (fun ω => A0 (n + 1) ω ^ 2))
        + 2 * (E p (fun ω => A1 n ω ^ 2) - E p (fun ω => A0 n ω ^ 2))
        + 8 * E p (fun ω => A0 (n + 1) ω - (A0 n ω + A1 n ω) / 2) := by
  have h1 : E p (fun ω => (A0 n ω - A1 n ω) ^ 2)
      ≤ E p (fun ω => 4 * (A0 n ω ^ 2 - A0 (n + 1) ω ^ 2)
          + 2 * (A1 n ω ^ 2 - A0 n ω ^ 2)
          + 8 * (A0 (n + 1) ω - (A0 n ω + A1 n ω) / 2)) := by
    unfold E
    apply Finset.sum_le_sum
    intro ω _
    obtain ⟨a0, a1⟩ := hA0 n ω
    obtain ⟨b0, b1⟩ := hA1 n ω
    obtain ⟨c0, c1⟩ := hA0 (n + 1) ω
    exact mul_le_mul_of_nonneg_left
      (det_ineq (A0 n ω) (A1 n ω) (A0 (n + 1) ω) a0 a1 b0 b1 (hmono n ω) c1) (hp ω)
  have h2 : E p (fun ω => 4 * (A0 n ω ^ 2 - A0 (n + 1) ω ^ 2)
          + 2 * (A1 n ω ^ 2 - A0 n ω ^ 2)
          + 8 * (A0 (n + 1) ω - (A0 n ω + A1 n ω) / 2))
      = 4 * E p (fun ω => A0 n ω ^ 2 - A0 (n + 1) ω ^ 2)
        + 2 * E p (fun ω => A1 n ω ^ 2 - A0 n ω ^ 2)
        + 8 * E p (fun ω => A0 (n + 1) ω - (A0 n ω + A1 n ω) / 2) :=
    E_comb p (fun ω => A0 n ω ^ 2 - A0 (n + 1) ω ^ 2)
      (fun ω => A1 n ω ^ 2 - A0 n ω ^ 2)
      (fun ω => A0 (n + 1) ω - (A0 n ω + A1 n ω) / 2) 4 2 8
  have h3 : E p (fun ω => A0 n ω ^ 2 - A0 (n + 1) ω ^ 2)
      = E p (fun ω => A0 n ω ^ 2) - E p (fun ω => A0 (n + 1) ω ^ 2) :=
    E_sub p (fun ω => A0 n ω ^ 2) (fun ω => A0 (n + 1) ω ^ 2)
  have h4 : E p (fun ω => A1 n ω ^ 2 - A0 n ω ^ 2)
      = E p (fun ω => A1 n ω ^ 2) - E p (fun ω => A0 n ω ^ 2) :=
    E_sub p (fun ω => A1 n ω ^ 2) (fun ω => A0 n ω ^ 2)
  rw [h2, h3, h4] at h1
  exact h1

/-- Explicit telescoping bound over the levels `m = 2^n`, `n < h`. -/
theorem telescope (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (A0 A1 : ℕ → Ω → ℝ) (d : ℕ → ℝ) (ε : ℝ)
    (hA0 : ∀ n ω, 0 ≤ A0 n ω ∧ A0 n ω ≤ 1)
    (hA1 : ∀ n ω, 0 ≤ A1 n ω ∧ A1 n ω ≤ 1)
    (hmono : ∀ n ω, (A0 n ω + A1 n ω) / 2 ≤ A0 (n + 1) ω)
    (hshift : ∀ n, E p (fun ω => A1 n ω ^ 2) ≤ E p (fun ω => A0 n ω ^ 2) + (2:ℝ) ^ n * ε)
    (hrep : ∀ n, E p (fun ω => A0 (n + 1) ω - (A0 n ω + A1 n ω) / 2)
        ≤ d (n + 1) - d n + 2 * ((2:ℝ) ^ n * ε))
    (h : ℕ) :
    ∑ n ∈ Finset.range h, E p (fun ω => (A0 n ω - A1 n ω) ^ 2)
      ≤ 4 * (E p (fun ω => A0 0 ω ^ 2) - E p (fun ω => A0 h ω ^ 2))
        + 8 * (d h - d 0) + 18 * ∑ n ∈ Finset.range h, (2:ℝ) ^ n * ε := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hl := level_bound p hp A0 A1 hA0 hA1 hmono k
    have hs := hshift k
    have hr := hrep k
    linarith

-- Scope: finite adjacent-block dyadic bound (k=0, l=1). This holds on a finite
-- probability space with the shift estimate and the translated monotone
-- replacement estimate as hypotheses. If `2^h ε ≤ 1`, then the sum over the levels
-- `m = 1, 2, ..., 2^(h-1)` is at most `30`, independent of `h`.
theorem dyadic_finite (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (A0 A1 : ℕ → Ω → ℝ) (d : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hA0 : ∀ n ω, 0 ≤ A0 n ω ∧ A0 n ω ≤ 1)
    (hA1 : ∀ n ω, 0 ≤ A1 n ω ∧ A1 n ω ≤ 1)
    (hd : ∀ n, 0 ≤ d n ∧ d n ≤ 1)
    (hmono : ∀ n ω, (A0 n ω + A1 n ω) / 2 ≤ A0 (n + 1) ω)
    (hshift : ∀ n, E p (fun ω => A1 n ω ^ 2) ≤ E p (fun ω => A0 n ω ^ 2) + (2:ℝ) ^ n * ε)
    (hrep : ∀ n, E p (fun ω => A0 (n + 1) ω - (A0 n ω + A1 n ω) / 2)
        ≤ d (n + 1) - d n + 2 * ((2:ℝ) ^ n * ε))
    (h : ℕ) (hpow : (2:ℝ) ^ h * ε ≤ 1) :
    ∑ n ∈ Finset.range h, E p (fun ω => (A0 n ω - A1 n ω) ^ 2) ≤ 30 := by
  have T := telescope p hp A0 A1 d ε hA0 hA1 hmono hshift hrep h
  have G := geom ε h
  have e1 : E p (fun ω => A0 0 ω ^ 2) ≤ 1 :=
    E_le_one p hp hp1 _ (fun ω => by
      obtain ⟨h1, h2⟩ := hA0 0 ω
      nlinarith)
  have e2 : 0 ≤ E p (fun ω => A0 h ω ^ 2) :=
    E_nonneg p hp _ (fun ω => sq_nonneg _)
  obtain ⟨dh0, dh1⟩ := hd h
  obtain ⟨d00, d01⟩ := hd 0
  linarith

end Main

end MarkovDyadic

#print axioms MarkovDyadic.det_ineq
#print axioms MarkovDyadic.telescope
#print axioms MarkovDyadic.dyadic_finite
