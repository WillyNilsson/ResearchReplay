import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# HalfQuadric: formula (16) via a two-state recurrence

Fix an integer polynomial `P` (the generating polynomial of the ordinary
letters by degree) and a distinguished degree `p` (the extra letter `X^p`).
Words of length `m` are built one letter at a time. We track two
generating polynomials:

* `E_m`: words with an even number of distinguished letters;
* `O_m`: words with an odd number of distinguished letters.

Appending an ordinary letter keeps the parity. Appending the distinguished
letter swaps it. This gives the two-state recurrence

* `E_0 = 1` and `O_0 = 0`;
* `E_{m+1} = P E_m + X^p O_m`;
* `O_{m+1} = P O_m + X^p E_m`.

The parity-count identity is **derived** from this recurrence, not assumed.
Nonnegativity of the letters is not needed for the algebraic identities.
-/

namespace HalfQuadric

open Polynomial

/-- The two-state recurrence `(E_m, O_m)`. -/
noncomputable def EO (P : ℤ[X]) (p : ℕ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 0)
  | m + 1 => (P * (EO P p m).1 + X ^ p * (EO P p m).2,
              P * (EO P p m).2 + X ^ p * (EO P p m).1)

/-- Scope: exact closed forms for all `m`:
`2 E_m = (P + X^p)^m + (P - X^p)^m` and `2 O_m = (P + X^p)^m - (P - X^p)^m`. -/
theorem EO_formula (P : ℤ[X]) (p : ℕ) (m : ℕ) :
    2 * (EO P p m).1 = (P + X ^ p) ^ m + (P - X ^ p) ^ m ∧
    2 * (EO P p m).2 = (P + X ^ p) ^ m - (P - X ^ p) ^ m := by
  induction m with
  | zero =>
    show (2 : ℤ[X]) * 1 = (P + X ^ p) ^ 0 + (P - X ^ p) ^ 0 ∧
      (2 : ℤ[X]) * 0 = (P + X ^ p) ^ 0 - (P - X ^ p) ^ 0
    constructor <;> ring
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    show 2 * (P * (EO P p m).1 + X ^ p * (EO P p m).2)
          = (P + X ^ p) ^ (m + 1) + (P - X ^ p) ^ (m + 1) ∧
        2 * (P * (EO P p m).2 + X ^ p * (EO P p m).1)
          = (P + X ^ p) ^ (m + 1) - (P - X ^ p) ^ (m + 1)
    exact ⟨by linear_combination P * h1 + X ^ p * h2,
           by linear_combination P * h2 + X ^ p * h1⟩

/-- Scope: coefficient extraction for the even count, in every degree `j`. -/
theorem coeff_even (P : ℤ[X]) (p m j : ℕ) :
    2 * (EO P p m).1.coeff j
      = ((P + X ^ p) ^ m).coeff j + ((P - X ^ p) ^ m).coeff j := by
  have h := (EO_formula P p m).1
  rw [two_mul] at h
  have h' := congrArg (fun q : ℤ[X] => q.coeff j) h
  simp only [coeff_add] at h'
  linarith

/-- Scope: coefficient extraction for the odd count, in every degree `j`. -/
theorem coeff_odd (P : ℤ[X]) (p m j : ℕ) :
    2 * (EO P p m).2.coeff j
      = ((P + X ^ p) ^ m).coeff j - ((P - X ^ p) ^ m).coeff j := by
  have h := (EO_formula P p m).2
  rw [two_mul] at h
  have h' := congrArg (fun q : ℤ[X] => q.coeff j) h
  simp only [coeff_add, coeff_sub] at h'
  linarith

/-- The ordinary letters of the even-dimensional quadric:
`1 + u + ... + u^(2p)`. -/
noncomputable def Pquad (p : ℕ) : ℤ[X] := ∑ i ∈ Finset.range (2 * p + 1), X ^ i

/-- Scope: formula (16). Take `P = 1 + u + ... + u^(2p)`, so that
`F = P + u^p`. Assume the denominator `[u^j] F^m` is positive. Then the
retained fraction `[u^j] E_m / [u^j] F^m` equals
`1/2 * (1 + [u^j](F - 2u^p)^m / [u^j] F^m)`. -/
theorem formula16 (p m j : ℕ)
    (hden : 0 < ((Pquad p + X ^ p) ^ m).coeff j) :
    (((EO (Pquad p) p m).1.coeff j : ℤ) : ℚ) / (((Pquad p + X ^ p) ^ m).coeff j : ℚ)
      = 1 / 2 * (1 + ((((Pquad p + X ^ p) - 2 * X ^ p) ^ m).coeff j : ℚ)
                    / (((Pquad p + X ^ p) ^ m).coeff j : ℚ)) := by
  have hF : (Pquad p + X ^ p) - 2 * X ^ p = Pquad p - X ^ p := by ring
  rw [hF]
  have hc := coeff_even (Pquad p) p m j
  have hc' : (2 : ℚ) * (((EO (Pquad p) p m).1.coeff j : ℤ) : ℚ)
      = (((Pquad p + X ^ p) ^ m).coeff j : ℚ) + (((Pquad p - X ^ p) ^ m).coeff j : ℚ) := by
    exact_mod_cast hc
  have hb : (((Pquad p + X ^ p) ^ m).coeff j : ℚ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast hden)
  rw [div_eq_iff hb]
  have hcan : (((Pquad p - X ^ p) ^ m).coeff j : ℚ) / (((Pquad p + X ^ p) ^ m).coeff j : ℚ)
      * (((Pquad p + X ^ p) ^ m).coeff j : ℚ) = (((Pquad p - X ^ p) ^ m).coeff j : ℚ) :=
    div_mul_cancel₀ _ hb
  linear_combination (1 / 2 : ℚ) * hc' - (1 / 2 : ℚ) * hcan

end HalfQuadric

#print axioms HalfQuadric.EO_formula
#print axioms HalfQuadric.coeff_even
#print axioms HalfQuadric.coeff_odd
#print axioms HalfQuadric.formula16
