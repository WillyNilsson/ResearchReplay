import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# StringOddBlock

Change-of-basis computation for the length-three auxiliary string (Eq. (3)).
We work over `ℚ` with `n = (N : ℚ)` and `x = (i : ℚ)`.
Coordinates are taken in the basis `v_i, v_{i-1} t, v_{i-2} t^2`.
-/

namespace StringOddBlock

/-- Coefficient vector of `W₀` in the basis `v_i, v_{i-1}t, v_{i-2}t²`. -/
def W0 (x : ℚ) : ℚ × ℚ × ℚ := (1, x, x * (x - 1) / 2)

/-- Coefficient vector of `W₁`. -/
def W1 (n x : ℚ) : ℚ × ℚ × ℚ := (1, x - (n + 1) / 2, (x - 1) * (x - n - 1) / 2)

/-- Coefficient vector of `W₂`. -/
def W2 (n x : ℚ) : ℚ × ℚ × ℚ := (1, x - n, (n - x) * (n + 1 - x) / 2)

def a0 (n x : ℚ) : ℚ := (n + 1 - x) * (n - x) / (n * (n + 1))
def a1 (n x : ℚ) : ℚ := 2 * x * (n - x) / (n ^ 2 - 1)
def a2 (n x : ℚ) : ℚ := x * (x - 1) / (n * (n - 1))

/-- The combination `a₀ W₀ + a₁ W₁ + a₂ W₂`. -/
def comb (n x : ℚ) : ℚ × ℚ × ℚ :=
  a0 n x • W0 x + a1 n x • W1 n x + a2 n x • W2 n x

lemma coord1 (n x : ℚ) (h3 : 3 ≤ n) :
    a0 n x * 1 + a1 n x * 1 + a2 n x * 1 = 1 := by
  have hn0 : n ≠ 0 := by intro h; linarith
  have hn1 : n - 1 ≠ 0 := by intro h; linarith
  have hn1' : n + 1 ≠ 0 := by intro h; linarith
  have hsq : n ^ 2 - 1 ≠ 0 := by
    have e : n ^ 2 - 1 = (n - 1) * (n + 1) := by ring
    rw [e]; exact mul_ne_zero hn1 hn1'
  unfold a0 a1 a2
  field_simp
  ring

lemma coord2 (n x : ℚ) (h3 : 3 ≤ n) :
    a0 n x * x + a1 n x * (x - (n + 1) / 2) + a2 n x * (x - n) = 0 := by
  have hn0 : n ≠ 0 := by intro h; linarith
  have hn1 : n - 1 ≠ 0 := by intro h; linarith
  have hn1' : n + 1 ≠ 0 := by intro h; linarith
  have hsq : n ^ 2 - 1 ≠ 0 := by
    have e : n ^ 2 - 1 = (n - 1) * (n + 1) := by ring
    rw [e]; exact mul_ne_zero hn1 hn1'
  unfold a0 a1 a2
  field_simp
  ring

lemma coord3 (n x : ℚ) (h3 : 3 ≤ n) :
    a0 n x * (x * (x - 1) / 2) + a1 n x * ((x - 1) * (x - n - 1) / 2)
      + a2 n x * ((n - x) * (n + 1 - x) / 2) = 0 := by
  have hn0 : n ≠ 0 := by intro h; linarith
  have hn1 : n - 1 ≠ 0 := by intro h; linarith
  have hn1' : n + 1 ≠ 0 := by intro h; linarith
  have hsq : n ^ 2 - 1 ≠ 0 := by
    have e : n ^ 2 - 1 = (n - 1) * (n + 1) := by ring
    rw [e]; exact mul_ne_zero hn1 hn1'
  unfold a0 a1 a2
  field_simp
  ring

/-- `a₀ W₀ + a₁ W₁ + a₂ W₂ = (1,0,0)`, i.e. it equals `v_i`. -/
theorem comb_eq (n x : ℚ) (h3 : 3 ≤ n) : comb n x = (1, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [comb, W0, W1, W2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact coord1 n x h3
  · simp only [comb, W0, W1, W2, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
      Prod.smul_fst, smul_eq_mul]
    exact coord2 n x h3
  · simp only [comb, W0, W1, W2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact coord3 n x h3

lemma eq3_core (n x : ℚ) (h3 : 3 ≤ n) :
    x * a0 n x / (n + 2) - (x - (n + 1) / 2) * a1 n x / n + (x - n) * a2 n x / (n - 2)
      = 2 * x * (n - x) * (n - 2 * x) / (n * (n ^ 2 - 4)) := by
  have hn0 : n ≠ 0 := by intro h; linarith
  have hn1 : n - 1 ≠ 0 := by intro h; linarith
  have hn1' : n + 1 ≠ 0 := by intro h; linarith
  have hn2 : n - 2 ≠ 0 := by intro h; linarith
  have hn2' : n + 2 ≠ 0 := by intro h; linarith
  have hsq : n ^ 2 - 1 ≠ 0 := by
    have e : n ^ 2 - 1 = (n - 1) * (n + 1) := by ring
    rw [e]; exact mul_ne_zero hn1 hn1'
  have hsq4 : n ^ 2 - 4 ≠ 0 := by
    have e : n ^ 2 - 4 = (n - 2) * (n + 2) := by ring
    rw [e]; exact mul_ne_zero hn2 hn2'
  unfold a0 a1 a2
  field_simp
  ring

/-- The `i = 1` case: `a₂ = 0`, so `W₂` is not needed, and the first two
coordinates already give `v_1 = a₀ W₀ + a₁ W₁`. -/
theorem case_one (n : ℚ) (h3 : 3 ≤ n) :
    a2 n 1 = 0 ∧ a0 n 1 * 1 + a1 n 1 * 1 = 1 ∧
      a0 n 1 * 1 + a1 n 1 * (1 - (n + 1) / 2) = 0 := by
  have ha2 : a2 n 1 = 0 := by simp [a2]
  refine ⟨ha2, ?_, ?_⟩
  · have h := coord1 n 1 h3
    rw [ha2] at h
    linarith
  · have h := coord2 n 1 h3
    rw [ha2] at h
    linarith

/-- Scope: for every odd natural `N ≥ 3` and `0 < i < N`, over `ℚ`:
the three coordinates of `a₀W₀ + a₁W₁ + a₂W₂` are `(1,0,0)`; the weighted
second coordinate equals the right side of Eq. (3), including `(-1)^i`;
and this value is nonzero (using that `N` is odd, so `N ≠ 2i`). -/
theorem main (N i : ℕ) (hodd : N % 2 = 1) (hN : 3 ≤ N) (hi0 : 0 < i) (hiN : i < N) :
    comb (N : ℚ) (i : ℚ) = (1, 0, 0) ∧
    (-1 : ℚ) ^ i * ((i : ℚ) * a0 N i / ((N : ℚ) + 2)
        - ((i : ℚ) - ((N : ℚ) + 1) / 2) * a1 N i / (N : ℚ)
        + ((i : ℚ) - N) * a2 N i / ((N : ℚ) - 2))
      = (-1 : ℚ) ^ i * (2 * (i : ℚ) * ((N : ℚ) - i) * ((N : ℚ) - 2 * i)
          / ((N : ℚ) * ((N : ℚ) ^ 2 - 4))) ∧
    (-1 : ℚ) ^ i * (2 * (i : ℚ) * ((N : ℚ) - i) * ((N : ℚ) - 2 * i)
          / ((N : ℚ) * ((N : ℚ) ^ 2 - 4))) ≠ 0 := by
  have h3 : (3 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  refine ⟨comb_eq _ _ h3, by rw [eq3_core _ _ h3], ?_⟩
  have hn0 : (N : ℚ) ≠ 0 := by intro h; linarith
  have hn2 : (N : ℚ) - 2 ≠ 0 := by intro h; linarith
  have hn2' : (N : ℚ) + 2 ≠ 0 := by intro h; linarith
  have hsq4 : (N : ℚ) ^ 2 - 4 ≠ 0 := by
    have e : (N : ℚ) ^ 2 - 4 = ((N : ℚ) - 2) * ((N : ℚ) + 2) := by ring
    rw [e]; exact mul_ne_zero hn2 hn2'
  have hx : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnx : (N : ℚ) - i ≠ 0 := by
    intro h
    have e : (N : ℚ) = (i : ℚ) := by linarith
    have e' : N = i := by exact_mod_cast e
    omega
  have hn2x : (N : ℚ) - 2 * i ≠ 0 := by
    intro h
    have e : (N : ℚ) = ((2 * i : ℕ) : ℚ) := by push_cast; linarith
    have e' : N = 2 * i := by exact_mod_cast e
    omega
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  refine div_ne_zero ?_ (mul_ne_zero hn0 hsq4)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hnx) hn2x

end StringOddBlock

#print axioms StringOddBlock.comb_eq
#print axioms StringOddBlock.case_one
#print axioms StringOddBlock.main
