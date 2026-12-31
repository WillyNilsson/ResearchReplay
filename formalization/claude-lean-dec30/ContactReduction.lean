-- Algebraic core of the Catalan gluing step, equation (3) of the manuscript.
-- Characteristic two is encoded by the hypothesis `(2 : k) = 0` on the field `k`.
-- For a field this is equivalent to `CharP k 2`.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ContactReduction

open Polynomial

variable {k : Type*} [Field k]

/-- In characteristic two the constant polynomial `2` vanishes. -/
lemma two_eq_zero_poly (h2 : (2 : k) = 0) : (2 : k[X]) = 0 := by
  have e : (C (2 : k) : k[X]) = 2 := by
    have : (2 : k) = 1 + 1 := by norm_num
    rw [this, C_add, C_1]
    norm_num
  rw [← e, h2, C_0]

-- Scope: over a field `k` with `2 = 0`, let `G` satisfy `G^2 + G = X + X^(2r)`,
-- `G(0) = 0` and `deg G = r`, and assume `1 ≤ L ≤ 2r` and `r ≤ h ≤ m < 2r`.
-- The first condition is the existence of `Q, P` with `Q(0) = 1`, `deg Q ≤ h`,
-- `deg P ≤ m` and `X^(2r+L) ∣ (G + X^(2r)) Q + P`.
-- The second condition is the existence of `V, W` with `V(0) = 1`, `deg V ≤ h - r`,
-- `deg W ≤ m - r` and `X^L ∣ G V + W`.
-- The theorem states that these two conditions are equivalent.
-- The witnesses are the explicit ones from the manuscript:
-- `V = (P + G Q) / X^(2r)` and `W = Q + (1 + G) V` in one direction,
-- and `Q = W + (1 + G) V` and `P = G W + X V` in the other.
theorem reduction_iff (h2 : (2 : k) = 0) {G : k[X]} {r L h m : ℕ}
    (hG : G ^ 2 + G = X + X ^ (2 * r)) (hG0 : G.coeff 0 = 0)
    (hGdeg : G.natDegree = r) (hL1 : 1 ≤ L) (hL2 : L ≤ 2 * r)
    (hrh : r ≤ h) (hhm : h ≤ m) (hm : m < 2 * r) :
    (∃ Q P : k[X], Q.coeff 0 = 1 ∧ Q.natDegree ≤ h ∧ P.natDegree ≤ m ∧
        X ^ (2 * r + L) ∣ (G + X ^ (2 * r)) * Q + P) ↔
    (∃ V W : k[X], V.coeff 0 = 1 ∧ V.natDegree ≤ h - r ∧ W.natDegree ≤ m - r ∧
        X ^ L ∣ G * V + W) := by
  have h2p : (2 : k[X]) = 0 := two_eq_zero_poly h2
  have hGne : G ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hGdeg
    omega
  have hXne : (X : k[X]) ^ (2 * r) ≠ 0 := pow_ne_zero _ X_ne_zero
  constructor
  · rintro ⟨Q, P, hQ0, hQd, hPd, hdiv⟩
    have h1 : X ^ (2 * r) ∣ P + G * Q := by
      have ha : (X : k[X]) ^ (2 * r) ∣ (G + X ^ (2 * r)) * Q + P :=
        dvd_trans (pow_dvd_pow X (by omega)) hdiv
      have hb : (X : k[X]) ^ (2 * r) ∣ X ^ (2 * r) * Q := dvd_mul_right _ _
      have hs := dvd_sub ha hb
      have heq : (G + X ^ (2 * r)) * Q + P - X ^ (2 * r) * Q = P + G * Q := by ring
      rwa [heq] at hs
    obtain ⟨V, hV⟩ := h1
    have hsum : (G + X ^ (2 * r)) * Q + P = X ^ (2 * r) * (V + Q) := by
      linear_combination hV
    have hVQ : X ^ L ∣ V + Q := by
      rw [hsum, pow_add] at hdiv
      exact (mul_dvd_mul_iff_left hXne).mp hdiv
    have hc : (V + Q).coeff 0 = 0 := by
      rw [← X_dvd_iff]
      exact dvd_trans (dvd_pow_self X (by omega)) hVQ
    rw [coeff_add, hQ0] at hc
    have hV0 : V.coeff 0 = 1 := by linear_combination hc - h2
    have hVne : V ≠ 0 := by
      intro hz
      rw [hz, coeff_zero] at hV0
      exact zero_ne_one hV0
    have hVd : V.natDegree ≤ h - r := by
      have e1 : (X ^ (2 * r) * V).natDegree = 2 * r + V.natDegree := by
        rw [natDegree_mul hXne hVne, natDegree_X_pow]
      have e2 : (P + G * Q).natDegree ≤ r + h := by
        have h3 : (G * Q).natDegree ≤ r + h := by
          have := natDegree_mul_le (p := G) (q := Q)
          omega
        exact le_trans (natDegree_add_le _ _) (max_le (by omega) h3)
      rw [hV, e1] at e2
      omega
    refine ⟨V, Q + (1 + G) * V, hV0, hVd, ?_, ?_⟩
    · have hGW : G * (Q + (1 + G) * V) = P + X * V := by
        linear_combination V * hG - hV + (G * Q) * h2p
      by_cases hW : Q + (1 + G) * V = 0
      · rw [hW, natDegree_zero]
        exact Nat.zero_le _
      · have e1 : (G * (Q + (1 + G) * V)).natDegree
            = r + (Q + (1 + G) * V).natDegree := by
          rw [natDegree_mul hGne hW, hGdeg]
        have e2 : (P + X * V).natDegree ≤ m := by
          have h3 : (X * V).natDegree ≤ m := by
            have := natDegree_mul_le (p := X) (q := V)
            have := natDegree_X_le (R := k)
            omega
          exact le_trans (natDegree_add_le _ _) (max_le hPd h3)
        rw [← hGW, e1] at e2
        omega
    · have heq : G * V + (Q + (1 + G) * V) = V + Q := by
        linear_combination (G * V) * h2p
      rw [heq]
      exact hVQ
  · rintro ⟨V, W, hV0, hVd, hWd, hdiv⟩
    have hW0 : W.coeff 0 = 0 := by
      have hc : (G * V + W).coeff 0 = 0 := by
        rw [← X_dvd_iff]
        exact dvd_trans (dvd_pow_self X (by omega)) hdiv
      rw [coeff_add, mul_coeff_zero, hG0, zero_mul, zero_add] at hc
      exact hc
    refine ⟨W + (1 + G) * V, G * W + X * V, ?_, ?_, ?_, ?_⟩
    · simp [coeff_add, mul_coeff_zero, hG0, hW0, hV0]
    · have h1G : (1 + G).natDegree ≤ r :=
        le_trans (natDegree_add_le _ _)
          (max_le (by rw [natDegree_one]; exact Nat.zero_le _) (le_of_eq hGdeg))
      have h3 : ((1 + G) * V).natDegree ≤ h := by
        have := natDegree_mul_le (p := 1 + G) (q := V)
        omega
      exact le_trans (natDegree_add_le _ _) (max_le (by omega) h3)
    · have h3 : (G * W).natDegree ≤ m := by
        have := natDegree_mul_le (p := G) (q := W)
        omega
      have h4 : (X * V).natDegree ≤ m := by
        have := natDegree_mul_le (p := X) (q := V)
        have := natDegree_X_le (R := k)
        omega
      exact le_trans (natDegree_add_le _ _) (max_le h3 h4)
    · have hid : (G + X ^ (2 * r)) * (W + (1 + G) * V) + (G * W + X * V)
          = X ^ (2 * r) * (G * V + W) := by
        linear_combination V * hG + (G * W + X ^ (2 * r) * V + X * V) * h2p
      rw [hid, pow_add]
      exact mul_dvd_mul_left _ hdiv

end ContactReduction

#print axioms ContactReduction.reduction_iff
