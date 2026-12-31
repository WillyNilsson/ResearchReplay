import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# SexticNormLift

Setting: `R` is a commutative ring with involution `star`. `π` is a fixed
uniformizer with `star π = π`. Congruence modulo `π^k` is modelled as
divisibility `π^k ∣ a - b`.

Precise hypotheses used:
* `hcan`: `π` is cancellable, i.e. `π * a = π * b → a = b`.
* `htr`: the residue trace is surjective on fixed elements. For every
  `c` with `star c = c` there is `u` with `u + star u ≡ c (mod π)`.
* `ht`: the target `t` is fixed (`star t = t`).
* `hw0`: `t` is invertible modulo `π`.
* `h1`: the initial residue norm condition `N x ≡ t (mod π)`.

No completeness or topology is used. We obtain solutions modulo every
power `π^n` by finite induction.
-/

namespace SexticNormLift

variable {R : Type*} [CommRing R] [StarRing R]

/-- The norm `N(x) = x * star x`. -/
def N (x : R) : R := x * star x

/-- Key congruence: for `n ≥ 1`,
`N(x(1+π^n u)) ≡ N(x)(1+π^n(u+star u)) (mod π^(n+1))`. -/
theorem norm_lift {π : R} (hπ : star π = π) {n : ℕ} (hn : 1 ≤ n) (x u : R) :
    π ^ (n + 1) ∣ N (x * (1 + π ^ n * u)) - N x * (1 + π ^ n * (u + star u)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨x * star x * π ^ k * u * star u, ?_⟩
  simp only [N, star_mul', star_add, star_one, star_pow, hπ]
  ring

/-- Cancellation of `π` propagates to powers of `π`. -/
theorem pow_cancel {π : R} (hcan : ∀ a b : R, π * a = π * b → a = b) :
    ∀ (n : ℕ) (a b : R), π ^ n * a = π ^ n * b → a = b := by
  intro n
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih =>
    intro a b h
    apply hcan
    apply ih
    calc π ^ n * (π * a) = π ^ (n + 1) * a := by ring
      _ = π ^ (n + 1) * b := h
      _ = π ^ n * (π * b) := by ring

theorem star_N (x : R) : star (N x) = N x := by
  simp only [N, star_mul', star_star]; ring

/-- One lifting step: from `N x ≡ t (mod π^n)` we get a corrected element
`x(1+π^n u)` with `N ≡ t (mod π^(n+1))`. Here `w` is a fixed inverse of
`t` modulo `π`. -/
theorem lift_step {π : R} (hπ : star π = π)
    (hcan : ∀ a b : R, π * a = π * b → a = b)
    (htr : ∀ c : R, star c = c → ∃ u : R, π ∣ u + star u - c)
    {t w : R} (ht : star t = t) (hw : star w = w) (htw : π ∣ t * w - 1)
    {n : ℕ} (hn : 1 ≤ n) {x : R} (hx : π ^ n ∣ N x - t) :
    ∃ u : R, π ^ (n + 1) ∣ N (x * (1 + π ^ n * u)) - t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, hNt⟩ := hx
  obtain ⟨b, hb⟩ := htw
  -- the error term `e` is fixed
  have he : star e = e := by
    apply pow_cancel hcan (k + 1)
    have h1 := congrArg star hNt
    simp only [star_sub, star_N, ht, star_mul', star_pow, hπ] at h1
    exact h1.symm.trans hNt
  have hfix : star (-(w * e)) = -(w * e) := by
    simp only [star_neg, star_mul', hw, he]
  obtain ⟨u, a, hs⟩ := htr _ hfix
  obtain ⟨d, hd⟩ := norm_lift hπ (n := k + 1) (by omega) x u
  refine ⟨u, d + (-(π ^ k * e * e * w) - e * b + N x * a), ?_⟩
  linear_combination hd + (1 - π ^ (k + 1) * w * e) * hNt
    + (π ^ (k + 1) * N x) * hs - (π ^ (k + 1) * e) * hb

/-- A fixed inverse of `t` modulo `π` exists once some inverse exists. -/
theorem fixed_inverse {π : R} (hπ : star π = π) {t : R} (ht : star t = t)
    (hw0 : ∃ w : R, π ∣ t * w - 1) :
    ∃ w : R, star w = w ∧ π ∣ t * w - 1 := by
  obtain ⟨w, b, hb⟩ := hw0
  have hb' : t * star w - 1 = π * star b := by
    have h := congrArg star hb
    simp only [star_sub, star_mul', star_one, ht, hπ] at h
    linear_combination h
  refine ⟨w * star w * t, ?_, b * (t * star w) + star b, ?_⟩
  · simp only [star_mul', star_star, ht]; ring
  · linear_combination (t * star w) * hb + hb'

/-- Principal theorem (scope: the dyadic-safe successive lifting, with no
completeness assumption). Under the stated hypotheses, if `N x ≡ t (mod π)`
then for every `n ≥ 1` there is `y ≡ x (mod π)` with `N y ≡ t (mod π^n)`. -/
theorem norm_solutions_all_powers {π : R} (hπ : star π = π)
    (hcan : ∀ a b : R, π * a = π * b → a = b)
    (htr : ∀ c : R, star c = c → ∃ u : R, π ∣ u + star u - c)
    {t : R} (ht : star t = t) (hw0 : ∃ w : R, π ∣ t * w - 1)
    {x : R} (h1 : π ∣ N x - t) :
    ∀ n : ℕ, 1 ≤ n → ∃ y : R, π ^ n ∣ N y - t ∧ π ∣ y - x := by
  obtain ⟨w, hw, htw⟩ := fixed_inverse hπ ht hw0
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨x, by simpa using h1, by simp⟩
  | succ n hn ih =>
    obtain ⟨y, hy, hyx⟩ := ih
    obtain ⟨u, hu⟩ := lift_step hπ hcan htr ht hw htw hn hy
    refine ⟨y * (1 + π ^ n * u), hu, ?_⟩
    have heq : y * (1 + π ^ n * u) - x = (y - x) + π ^ n * (y * u) := by ring
    rw [heq]
    exact dvd_add hyx (dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) _)

end SexticNormLift

-- Scope: key norm congruence N(x(1+π^n u)) ≡ N(x)(1+π^n(u+star u)) mod π^(n+1).
#print axioms SexticNormLift.norm_lift
-- Scope: a single correction step from modulus π^n to π^(n+1).
#print axioms SexticNormLift.lift_step
-- Scope: solutions modulo every power π^n by induction (no completeness).
#print axioms SexticNormLift.norm_solutions_all_powers
