import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SquareSign

/-- The signed defect term `(b-1) c (1 - b^(-2c))` over `ℚ` (integer power). -/
def D (b : ℚ) (c : ℤ) : ℚ := (b - 1) * (c : ℚ) * (1 - b ^ (-2 * c))

/-- The primitive scalar `p_N(z) = (1 - z^N) / (N (1 - z))`. -/
def p (N : ℕ) (z : ℚ) : ℚ := (1 - z ^ N) / (N * (1 - z))

theorem one_lt_pow_succ (b : ℚ) (hb : 1 < b) (n : ℕ) : 1 < b ^ (n + 1) := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    rw [pow_succ]
    nlinarith [mul_pos (sub_pos.mpr ih) (sub_pos.mpr hb)]

theorem pow_lt_one_succ (b : ℚ) (hb0 : 0 < b) (hb1 : b < 1) (n : ℕ) :
    b ^ (n + 1) < 1 := by
  induction n with
  | zero => simpa using hb1
  | succ n ih =>
    rw [pow_succ]
    nlinarith [mul_pos (pow_pos hb0 (n + 1)) (sub_pos.mpr hb1)]

theorem lemA (b x k : ℚ) (hk : 0 < k) (hb : 1 < b) (hx : 1 < x) :
    0 < (b - 1) * k * (1 - x⁻¹) := by
  have hx0 : 0 < x := by linarith
  have hy : x⁻¹ * x = 1 := inv_mul_cancel₀ (ne_of_gt hx0)
  have hy0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have h1 : x⁻¹ < 1 := by nlinarith
  exact mul_pos (mul_pos (by linarith) hk) (by linarith)

theorem lemB (b x k : ℚ) (hk : 0 < k) (hb0 : 0 < b) (hb : b < 1)
    (hx0 : 0 < x) (hx : x < 1) :
    0 < (b - 1) * k * (1 - x⁻¹) := by
  have hy : x⁻¹ * x = 1 := inv_mul_cancel₀ (ne_of_gt hx0)
  have hy0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have h1 : 1 < x⁻¹ := by nlinarith [mul_pos hy0 (sub_pos.mpr hx)]
  have h : 0 < (1 - b) * (x⁻¹ - 1) := mul_pos (by linarith) (by linarith)
  have he : (b - 1) * k * (1 - x⁻¹) = k * ((1 - b) * (x⁻¹ - 1)) := by ring
  rw [he]
  exact mul_pos hk h

theorem lemC (b x k : ℚ) (hk : 0 < k) (hb : 1 < b) (hx : 1 < x) :
    0 < (b - 1) * (-k) * (1 - x) := by
  have h : 0 < (b - 1) * (x - 1) := mul_pos (by linarith) (by linarith)
  have he : (b - 1) * (-k) * (1 - x) = k * ((b - 1) * (x - 1)) := by ring
  rw [he]
  exact mul_pos hk h

theorem lemD (b x k : ℚ) (hk : 0 < k) (hb : b < 1) (hx : x < 1) :
    0 < (b - 1) * (-k) * (1 - x) := by
  have h : 0 < (1 - b) * (1 - x) := mul_pos (by linarith) (by linarith)
  have he : (b - 1) * (-k) * (1 - x) = k * ((1 - b) * (1 - x)) := by ring
  rw [he]
  exact mul_pos hk h

theorem term_pos (b : ℚ) (hb : 0 < b) (hb1 : b ≠ 1) (c : ℤ) (hc : c ≠ 0) :
    0 < D b c := by
  unfold D
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c = n ∨ c = -(n : ℤ) := ⟨c.natAbs, Int.natAbs_eq c⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exfalso
    apply hc
    subst h0
    rcases hn with h | h <;> simpa using h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hk : 0 < (m : ℚ) + 1 := by
      have := (Nat.cast_nonneg m : (0 : ℚ) ≤ m)
      linarith
    rcases hn with rfl | rfl
    · have he : -2 * ((m + 1 : ℕ) : ℤ) = -(((2 * m + 1 + 1 : ℕ)) : ℤ) := by
        push_cast; ring
      have hcast : ((((m + 1 : ℕ) : ℤ)) : ℚ) = (m : ℚ) + 1 := by
        push_cast; ring
      rw [he, zpow_neg, zpow_natCast, hcast]
      rcases lt_or_gt_of_ne hb1 with hlt | hgt
      · exact lemB b _ _ hk hb hlt (pow_pos hb _) (pow_lt_one_succ b hb hlt (2 * m + 1))
      · exact lemA b _ _ hk hgt (one_lt_pow_succ b hgt (2 * m + 1))
    · have he : -2 * -((m + 1 : ℕ) : ℤ) = ((2 * m + 1 + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have hcast : (((-((m + 1 : ℕ) : ℤ)) : ℤ) : ℚ) = -((m : ℚ) + 1) := by
        push_cast; ring
      rw [he, zpow_natCast, hcast]
      rcases lt_or_gt_of_ne hb1 with hlt | hgt
      · exact lemD b _ _ hk hlt (pow_lt_one_succ b hb hlt (2 * m + 1))
      · exact lemC b _ _ hk hgt (one_lt_pow_succ b hgt (2 * m + 1))

/-- Componentwise: for rational `b > 0`, `b ≠ 1` and any integer `c`,
`0 ≤ (b-1) c (1 - b^(-2c))`, with equality iff `c = 0`. -/
theorem defect_nonneg_iff (b : ℚ) (hb : 0 < b) (hb1 : b ≠ 1) (c : ℤ) :
    0 ≤ D b c ∧ (D b c = 0 ↔ c = 0) := by
  by_cases hc : c = 0
  · subst hc
    simp [D]
  · have h := term_pos b hb hb1 c hc
    exact ⟨h.le, ⟨fun h0 => absurd h0 h.ne', fun h0 => absurd h0 hc⟩⟩

/-- Summed over an arbitrary finite family with strictly positive weights:
the weighted sum is nonnegative, and vanishes iff every center is zero. -/
theorem weighted_sum (b : ℚ) (hb : 0 < b) (hb1 : b ≠ 1) {ι : Type*} (S : Finset ι)
    (w : ι → ℚ) (hw : ∀ s ∈ S, 0 < w s) (c : ι → ℤ) :
    0 ≤ ∑ s ∈ S, w s * D b (c s) ∧
      (∑ s ∈ S, w s * D b (c s) = 0 ↔ ∀ s ∈ S, c s = 0) := by
  have hterm : ∀ s ∈ S, 0 ≤ w s * D b (c s) := fun s hs =>
    mul_nonneg (hw s hs).le (defect_nonneg_iff b hb hb1 (c s)).1
  refine ⟨Finset.sum_nonneg hterm, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hterm]
  constructor
  · intro h s hs
    rcases mul_eq_zero.mp (h s hs) with h2 | h2
    · exact absurd h2 (hw s hs).ne'
    · exact ((defect_nonneg_iff b hb hb1 (c s)).2).mp h2
  · intro h s hs
    rw [h s hs]
    simp [D]

/-- Strings version: weights `N_s * u_s^2` with lengths `N_s ≥ 1` (multiplicities
folded into the family) and nonzero scalars `u_s`. -/
theorem strings_sum (b : ℚ) (hb : 0 < b) (hb1 : b ≠ 1) {ι : Type*} (S : Finset ι)
    (N : ι → ℕ) (hN : ∀ s ∈ S, 1 ≤ N s) (u : ι → ℚ) (hu : ∀ s ∈ S, u s ≠ 0)
    (c : ι → ℤ) :
    0 ≤ ∑ s ∈ S, ((N s : ℚ) * u s ^ 2) * D b (c s) ∧
      (∑ s ∈ S, ((N s : ℚ) * u s ^ 2) * D b (c s) = 0 ↔ ∀ s ∈ S, c s = 0) := by
  apply weighted_sum b hb hb1 S (fun s => (N s : ℚ) * u s ^ 2) _ c
  intro s hs
  have h1 : (0 : ℚ) < (N s : ℚ) := Nat.cast_pos.mpr (by have := hN s hs; omega)
  have h2 : (0 : ℚ) < u s ^ 2 := by
    rw [sq]; exact mul_self_pos.mpr (hu s hs)
  exact mul_pos h1 h2

/-- Negative-base identity: `p_N(-b) = (1 - (-b)^N) / (N (1 + b))`. -/
theorem p_neg (N : ℕ) (b : ℚ) : p N (-b) = (1 - (-b) ^ N) / (N * (1 + b)) := by
  simp only [p, sub_neg_eq_add]

/-- `p_N(-b) ≠ 0` for `N ≥ 1`, `b > 0`, `b ≠ 1`. -/
theorem p_neg_ne_zero (N : ℕ) (hN : 1 ≤ N) (b : ℚ) (hb : 0 < b) (hb1 : b ≠ 1) :
    p N (-b) ≠ 0 := by
  rw [p_neg]
  have hpow : b ^ N ≠ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rcases lt_or_gt_of_ne hb1 with h | h
    · exact (pow_lt_one_succ b hb h k).ne
    · exact (one_lt_pow_succ b h k).ne'
  have hnum : 1 - (-b) ^ N ≠ 0 := by
    rcases Nat.even_or_odd N with h | h
    · rw [h.neg_pow]
      intro h'
      exact hpow (by linarith)
    · rw [h.neg_pow]
      have := pow_pos hb N
      intro h'
      linarith
  have hNc : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb' : (1 + b : ℚ) ≠ 0 := (by linarith : (0 : ℚ) < 1 + b).ne'
  exact div_ne_zero hnum (mul_ne_zero hNc hb')

/-- Strings with `u_s = p_{N_s}(-b)`: automatically nonzero, so the sum is
nonnegative with equality iff all centers vanish. -/
theorem strings_sum_p (b : ℚ) (hb : 0 < b) (hb1 : b ≠ 1) {ι : Type*} (S : Finset ι)
    (N : ι → ℕ) (hN : ∀ s ∈ S, 1 ≤ N s) (c : ι → ℤ) :
    0 ≤ ∑ s ∈ S, ((N s : ℚ) * p (N s) (-b) ^ 2) * D b (c s) ∧
      (∑ s ∈ S, ((N s : ℚ) * p (N s) (-b) ^ 2) * D b (c s) = 0 ↔
        ∀ s ∈ S, c s = 0) :=
  strings_sum b hb hb1 S N hN (fun s => p (N s) (-b))
    (fun s hs => p_neg_ne_zero (N s) (hN s hs) b hb hb1) c

-- Scope: componentwise sign and equality case of the defect over ℚ.
#print axioms SquareSign.defect_nonneg_iff
-- Scope: arbitrary finite positively weighted sums.
#print axioms SquareSign.weighted_sum
-- Scope: string weights N_s * u_s^2 with u_s ≠ 0.
#print axioms SquareSign.strings_sum
-- Scope: negative-base identity for p_N.
#print axioms SquareSign.p_neg
-- Scope: nonvanishing of p_N(-b) for N ≥ 1, b > 0, b ≠ 1.
#print axioms SquareSign.p_neg_ne_zero
-- Scope: string sum with u_s = p_{N_s}(-b).
#print axioms SquareSign.strings_sum_p

end SquareSign
