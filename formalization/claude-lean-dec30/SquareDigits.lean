import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SquareDigits

Formalization of the arithmetic part of the "explicit test" (Section 5, square.tex
lines 159–191).

* Base-`t` digit encoding: if `|a_j| < t`, then `∑ a_j t^j = 0` iff all `a_j = 0`.
  This covers arbitrary signs, and also signs `ε_j = ±1` such as `(-1)^{j+⌊j/2⌋}`.
* The string identity `∑_s ∑_{i<N_s} (j_s+2i-n) c_s = ∑_s N_s c_s²`.
* The coefficients `a_d` grouped by degree, the graded identity
  `∑_d (d-n) a_d = ∑_s N_s c_s²`, and the bound `|a_d| ≤ n · mult_d`.
* The test: if `t > n · mult_d` for every degree `d` and the signed base-`t` sum
  vanishes, then every string center vanishes.

The geometric input (existence of the strings, the cycle `Z = DT`, and the
computation of its diagonal intersection) is outside the scope of this file.
-/

namespace SquareDigits

/-- One digit step: `a + t S = 0` and `|a| < t` force `a = 0` and `S = 0`. -/
lemma digit_step {t a S : ℤ} (ht : 0 < t) (ha : |a| < t) (h : a + t * S = 0) :
    a = 0 ∧ S = 0 := by
  rw [abs_lt] at ha
  obtain ⟨h1, h2⟩ := ha
  have hS : S = 0 := by
    rcases lt_trichotomy S 0 with hs | hs | hs
    · have : S ≤ -1 := by omega
      nlinarith
    · exact hs
    · have : 1 ≤ S := by omega
      nlinarith
  subst hS
  exact ⟨by simpa using h, rfl⟩

/-- Base-`t` digit encoding for integer digits of arbitrary sign. -/
theorem sum_digits_eq_zero_iff {t : ℤ} (ht : 0 < t) (m : ℕ) :
    ∀ a : ℕ → ℤ, (∀ j < m, |a j| < t) →
      ((∑ j ∈ Finset.range m, a j * t ^ j) = 0 ↔ ∀ j < m, a j = 0) := by
  induction m with
  | zero => intro a _; simp
  | succ m ih =>
    intro a ha
    rw [Finset.sum_range_succ']
    have key : ∑ j ∈ Finset.range m, a (j + 1) * t ^ (j + 1)
        = t * ∑ j ∈ Finset.range m, a (j + 1) * t ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [key]
    have ih' : (∑ j ∈ Finset.range m, a (j + 1) * t ^ j) = 0 ↔ ∀ j < m, a (j + 1) = 0 :=
      ih (fun j => a (j + 1)) (fun j hj => ha (j + 1) (by omega))
    constructor
    · intro h
      have h' : a 0 + t * (∑ j ∈ Finset.range m, a (j + 1) * t ^ j) = 0 := by
        rw [pow_zero] at h
        linarith
      obtain ⟨h0, hS⟩ := digit_step ht (ha 0 (by omega)) h'
      have hall := ih'.mp hS
      intro j hj
      cases j with
      | zero => exact h0
      | succ k => exact hall k (by omega)
    · intro h
      have hall : ∀ j < m, a (j + 1) = 0 := fun j hj => h (j + 1) (by omega)
      rw [ih'.mpr hall, h 0 (by omega)]
      simp

/-- Signed version: signs `ε_j = ±1`, e.g. `(-1)^{j+⌊j/2⌋}`. -/
theorem signed_digits_eq_zero_iff {t : ℤ} (ht : 0 < t) (m : ℕ) (a ε : ℕ → ℤ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) (ha : ∀ j < m, |a j| < t) :
    (∑ j ∈ Finset.range m, ε j * a j * t ^ j) = 0 ↔ ∀ j < m, a j = 0 := by
  have h : (∑ j ∈ Finset.range m, ε j * a j * t ^ j) = 0 ↔ ∀ j < m, ε j * a j = 0 :=
    sum_digits_eq_zero_iff ht m (fun j => ε j * a j)
      (fun j hj => by rcases hε j with e | e <;> simp [e, ha j hj])
  rw [h]
  refine forall₂_congr (fun j _ => ?_)
  rcases hε j with e | e <;> simp [e]

/-- `getD` agrees with indexing in range. -/
lemma getD_eq_get (l : List ℤ) (j : ℕ) (hj : j < l.length) : l.getD j 0 = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => first | simp | rfl
    | succ k =>
      have hk : k < xs.length := by simp at hj; omega
      first
        | (simp only [List.getD_cons_succ, List.getElem_cons_succ]; exact ih k hk)
        | simpa using ih k hk

/-- List version: digits `a_j = l[j]` with `|a_j| < t`. -/
theorem list_digits_eq_zero_iff {t : ℤ} (ht : 0 < t) (l : List ℤ)
    (hl : ∀ x ∈ l, |x| < t) :
    (∑ j ∈ Finset.range l.length, l.getD j 0 * t ^ j) = 0 ↔ ∀ x ∈ l, x = 0 := by
  have hl' : ∀ j < l.length, |l.getD j 0| < t := fun j hj => by
    rw [getD_eq_get l j hj]
    exact hl _ (List.getElem_mem hj)
  have h : (∑ j ∈ Finset.range l.length, l.getD j 0 * t ^ j) = 0
      ↔ ∀ j < l.length, l.getD j 0 = 0 :=
    sum_digits_eq_zero_iff ht l.length (fun j => l.getD j 0) hl'
  rw [h]
  constructor
  · intro H x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have := H i hi
    rwa [getD_eq_get l i hi] at this
  · intro H j hj
    rw [getD_eq_get l j hj]
    exact H _ (List.getElem_mem hj)

/-- Center of a string with start degree `j`, length `N`, dimension `n`. -/
def center (j : ℤ) (N : ℕ) (n : ℤ) : ℤ := j + N - 1 - n

lemma inner_sum (j n : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (j + 2 * (i : ℤ) - n) = (N : ℤ) * (j + N - 1 - n) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- String identity. The hypothesis `N_s ≥ 1` from the paper is not needed here. -/
theorem string_identity {ι : Type*} (S : Finset ι) (j : ι → ℤ) (N : ι → ℕ) (n : ℤ) :
    ∑ s ∈ S, ∑ i ∈ Finset.range (N s), (j s + 2 * (i : ℤ) - n) * center (j s) (N s) n
      = ∑ s ∈ S, (N s : ℤ) * center (j s) (N s) n ^ 2 := by
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Finset.sum_mul, inner_sum]
  unfold center
  ring

/-- Total center at degree `d`: sum of centers of strings passing through `d`. -/
def coeff {ι : Type*} (S : Finset ι) (j N : ι → ℕ) (n d : ℕ) : ℤ :=
  ∑ s ∈ S, ∑ i ∈ Finset.range (N s),
    if j s + 2 * i = d then center (j s) (N s) n else 0

/-- Multiplicity: number of string positions at degree `d`. -/
def mult {ι : Type*} (S : Finset ι) (j N : ι → ℕ) (d : ℕ) : ℕ :=
  ∑ s ∈ S, ∑ i ∈ Finset.range (N s), if j s + 2 * i = d then 1 else 0

lemma center_abs_le (j N n : ℕ) (hN : 1 ≤ N) (h : j + 2 * N ≤ 2 * n + 2) :
    |center (j : ℤ) N (n : ℤ)| ≤ n := by
  unfold center
  rw [abs_le]
  constructor <;> omega

/-- Graded identity, for strings lying in degrees `0..2n`. -/
theorem graded_identity {ι : Type*} (S : Finset ι) (j N : ι → ℕ) (n : ℕ)
    (hrange : ∀ s ∈ S, j s + 2 * N s ≤ 2 * n + 2) :
    ∑ d ∈ Finset.range (2 * n + 1), ((d : ℤ) - n) * coeff S j N n d
      = ∑ s ∈ S, (N s : ℤ) * center (j s) (N s) n ^ 2 := by
  calc ∑ d ∈ Finset.range (2 * n + 1), ((d : ℤ) - n) * coeff S j N n d
      = ∑ s ∈ S, ∑ i ∈ Finset.range (N s),
          ((j s : ℤ) + 2 * (i : ℤ) - n) * center (j s) (N s) n := by
        unfold coeff
        simp_rw [Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s hs => ?_)
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp_rw [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_range.mpr (by
          have := hrange s hs
          have := Finset.mem_range.mp hi
          omega))]
        push_cast
        ring
    _ = ∑ s ∈ S, (N s : ℤ) * center (j s) (N s) n ^ 2 :=
        string_identity S (fun s => (j s : ℤ)) N n

/-- Bound `|a_d| ≤ n · mult_d`. -/
theorem coeff_abs_le {ι : Type*} (S : Finset ι) (j N : ι → ℕ) (n d : ℕ)
    (hN : ∀ s ∈ S, 1 ≤ N s) (hrange : ∀ s ∈ S, j s + 2 * N s ≤ 2 * n + 2) :
    |coeff S j N n d| ≤ (n : ℤ) * (mult S j N d : ℤ) := by
  calc |coeff S j N n d|
      ≤ ∑ s ∈ S, ∑ i ∈ Finset.range (N s),
          |(if j s + 2 * i = d then center (j s) (N s) n else 0)| := by
        unfold coeff
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum (fun s _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ s ∈ S, ∑ i ∈ Finset.range (N s),
          (if j s + 2 * i = d then (n : ℤ) else 0) := by
        apply Finset.sum_le_sum
        intro s hs
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · exact center_abs_le (j s) (N s) n (hN s hs) (hrange s hs)
        · simp
    _ = (n : ℤ) * (mult S j N d : ℤ) := by
        unfold mult
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs <;> simp

/-- Scope: the explicit test (Section 5).
Strings have length `N_s ≥ 1` and lie in degrees `0..2n`. Take `t > n · mult_d`
at every degree, and signs `ε_d = ±1`. If `∑_d ε_d a_d t^d = 0`, then every
string center vanishes. The vanishing of the coefficients `a_d` is derived,
not assumed. -/
theorem centers_vanish {ι : Type*} (S : Finset ι) (j N : ι → ℕ) (n : ℕ)
    (hN : ∀ s ∈ S, 1 ≤ N s) (hrange : ∀ s ∈ S, j s + 2 * N s ≤ 2 * n + 2)
    (t : ℤ) (ht : ∀ d < 2 * n + 1, (n : ℤ) * (mult S j N d : ℤ) < t)
    (ε : ℕ → ℤ) (hε : ∀ d, ε d = 1 ∨ ε d = -1)
    (hZ : ∑ d ∈ Finset.range (2 * n + 1), ε d * coeff S j N n d * t ^ d = 0) :
    ∀ s ∈ S, center (j s) (N s) n = 0 := by
  have htpos : 0 < t := by
    have h1 := ht 0 (by omega)
    have h2 : (0 : ℤ) ≤ (n : ℤ) * (mult S j N 0 : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hbound : ∀ d < 2 * n + 1, |coeff S j N n d| < t := fun d hd =>
    lt_of_le_of_lt (coeff_abs_le S j N n d hN hrange) (ht d hd)
  have hzero : ∀ d < 2 * n + 1, coeff S j N n d = 0 :=
    (signed_digits_eq_zero_iff htpos (2 * n + 1) (fun d => coeff S j N n d) ε hε hbound).mp hZ
  have hsum := graded_identity S j N n hrange
  rw [Finset.sum_eq_zero (fun d hd => by
    rw [hzero d (Finset.mem_range.mp hd), mul_zero])] at hsum
  have hnn : ∀ s ∈ S, 0 ≤ (N s : ℤ) * center (j s) (N s) n ^ 2 := fun s _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum.symm
  intro s hs
  have h3 := h2 s hs
  have hNpos : (0 : ℤ) < N s := by
    have := hN s hs
    omega
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · simpa using h

#print axioms SquareDigits.sum_digits_eq_zero_iff
#print axioms SquareDigits.signed_digits_eq_zero_iff
#print axioms SquareDigits.list_digits_eq_zero_iff
#print axioms SquareDigits.string_identity
#print axioms SquareDigits.graded_identity
#print axioms SquareDigits.centers_vanish

end SquareDigits
