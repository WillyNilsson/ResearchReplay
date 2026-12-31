import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Contact comparison degree argument (ContactJump)

Over any field `k`, `β : k[X]` is a polynomial representing the truncated series
(through order `N+1`). The old pair `(P,Q)` has degrees `≤ m`, the new pair `(R,S)`
has degrees `≤ n`. Both denominators have constant coefficient `1`.
Rational functions `P/Q = R/S` are expressed by the cross-multiplied form `P*S = R*Q`.
-/

open Polynomial

namespace ContactJump

variable {k : Type*} [Field k]

/-- A nonzero polynomial divisible by `X^N` has natural degree at least `N`. -/
lemma le_natDegree_of_X_pow_dvd {f : k[X]} {N : ℕ} (hf : f ≠ 0)
    (h : (X : k[X]) ^ N ∣ f) : N ≤ f.natDegree := by
  obtain ⟨g, rfl⟩ := h
  have hg : g ≠ 0 := by
    rintro rfl
    exact hf (by simp)
  rw [natDegree_mul (pow_ne_zero N X_ne_zero) hg, natDegree_X_pow]
  omega

lemma cross_identity (β P Q R S : k[X]) :
    P * S - R * Q = Q * (S * β - R) - S * (Q * β - P) := by ring

lemma natDegree_cross_le {P Q R S : k[X]} {m n : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (hR : R.natDegree ≤ n) (hS : S.natDegree ≤ n) :
    (P * S - R * Q).natDegree ≤ m + n := by
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · calc (P * S).natDegree ≤ P.natDegree + S.natDegree := natDegree_mul_le
      _ ≤ m + n := Nat.add_le_add hP hS
  · have h1 : (R * Q).natDegree ≤ R.natDegree + Q.natDegree := natDegree_mul_le
    have h2 := Nat.add_le_add hR hQ
    omega

/-- Nonvanishing of the cross determinant: compare the coefficient of degree `N`
using that the new denominator `S` is a unit at the origin (`S.coeff 0 = 1`). -/
theorem cross_ne_zero {β P Q R S : k[X]} {N : ℕ}
    (hS0 : S.coeff 0 = 1)
    (h1 : (X : k[X]) ^ N ∣ Q * β - P)
    (h2 : (X : k[X]) ^ (N + 1) ∣ S * β - R)
    (h3 : ¬ (X : k[X]) ^ (N + 1) ∣ Q * β - P) :
    P * S - R * Q ≠ 0 := by
  intro hzero
  apply h3
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  have key : S * (Q * β - P) = Q * (S * β - R) := by
    linear_combination -hzero
  have key2 : (X : k[X]) ^ N * (S * A) = (X : k[X]) ^ N * (X * (Q * B)) := by
    linear_combination key - S * hA + Q * hB
  have key3 := mul_left_cancel₀ (pow_ne_zero N (X_ne_zero : (X : k[X]) ≠ 0)) key2
  have hA0 : A.coeff 0 = 0 := by
    have := congrArg (fun f : k[X] => f.coeff 0) key3
    simpa [mul_coeff_zero, hS0] using this
  rw [hA, pow_succ]
  exact mul_dvd_mul_left _ (X_dvd_iff.mpr hA0)

lemma div4_aux (a b : ℕ) (h : a ≤ 4 * b) : a / 4 ≤ b := by omega

/-- Scope: the full jump comparison. Under the hypotheses of the contact comparison,
`P*S - R*Q` is nonzero and divisible by `X^N`, hence `N ≤ m + n`; and if `n > m`
then `N^2 ≤ 4 n^2` and `N^2 / 4 ≤ n^2` (natural number arithmetic). -/
theorem contact_jump {β P Q R S : k[X]} {m n N : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (hR : R.natDegree ≤ n) (hS : S.natDegree ≤ n)
    (_hQ0 : Q.coeff 0 = 1) (hS0 : S.coeff 0 = 1)
    (h1 : (X : k[X]) ^ N ∣ Q * β - P)
    (h2 : (X : k[X]) ^ (N + 1) ∣ S * β - R)
    (h3 : ¬ (X : k[X]) ^ (N + 1) ∣ Q * β - P) :
    P * S - R * Q ≠ 0 ∧ (X : k[X]) ^ N ∣ P * S - R * Q ∧ N ≤ m + n ∧
      (m < n → N ^ 2 ≤ 4 * n ^ 2 ∧ N ^ 2 / 4 ≤ n ^ 2) := by
  have hne := cross_ne_zero hS0 h1 h2 h3
  have h2' : (X : k[X]) ^ N ∣ S * β - R :=
    dvd_trans (pow_dvd_pow X (Nat.le_succ N)) h2
  have hd : (X : k[X]) ^ N ∣ P * S - R * Q := by
    rw [cross_identity β P Q R S]
    exact dvd_sub (dvd_mul_of_dvd_right h2' _) (dvd_mul_of_dvd_right h1 _)
  have hle : N ≤ m + n :=
    le_trans (le_natDegree_of_X_pow_dvd hne hd) (natDegree_cross_le hP hQ hR hS)
  refine ⟨hne, hd, hle, ?_⟩
  intro hmn
  have h : N ≤ 2 * n := by omega
  have hsq : N ^ 2 ≤ 4 * n ^ 2 :=
    calc N ^ 2 = N * N := by ring
      _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul h h
      _ = 4 * n ^ 2 := by ring
  exact ⟨hsq, div4_aux _ _ hsq⟩

/-- Scope: two approximants at order `N` with degree bounds `m`, `n` and `m + n < N`
coincide as rational functions, i.e. `P*S = R*Q`. -/
theorem approximants_eq {β P Q R S : k[X]} {m n N : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (hR : R.natDegree ≤ n) (hS : S.natDegree ≤ n)
    (h1 : (X : k[X]) ^ N ∣ Q * β - P)
    (h2 : (X : k[X]) ^ N ∣ S * β - R)
    (hmn : m + n < N) :
    P * S = R * Q := by
  by_contra hne
  have hne' : P * S - R * Q ≠ 0 := sub_ne_zero.mpr hne
  have hd : (X : k[X]) ^ N ∣ P * S - R * Q := by
    rw [cross_identity β P Q R S]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  have ha := le_natDegree_of_X_pow_dvd hne' hd
  have hb := natDegree_cross_le hP hQ hR hS
  omega

end ContactJump

#print axioms ContactJump.cross_ne_zero
#print axioms ContactJump.contact_jump
#print axioms ContactJump.approximants_eq
