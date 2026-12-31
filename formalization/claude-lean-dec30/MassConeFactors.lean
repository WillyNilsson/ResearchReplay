import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# MassConeFactors

Linear-algebra core of the cone lemma (Lemma `cone`, after Bayer, Lemma 2.3).

Vectors are points of `ℝ × ℝ`, and `det u v = u.1 * v.2 - u.2 * v.1` plays the
role of `[z,w]_ℝ = Im(z̄ w)`.

Outside the scope of this file, and isolated as hypotheses:
* The categorical part of the lemma: phase bounds for the stable factors,
  obtained from the cone triangle and simplicity. Here it enters only as the
  strict sector hypotheses `0 < det F (C j)` and `0 < det (C j) (-A)`, together
  with additivity `∑ C j = F - A`.
* The Hom inequality `h⁰(A,F) ≤ 1 + ∑ h⁰(A,C_j)`. It requires the derived
  category and is not formalized here.

The norm bound is proved for an abstract subadditive, absolutely homogeneous
function `N`. The Euclidean modulus is one such function. As an instance we also
record the bound for the norm that Mathlib puts on `ℝ × ℝ`.
-/

namespace MassConeFactors

open Finset

/-- Signed determinant `[u,v] = u₁ v₂ - u₂ v₁`. -/
def det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

theorem det_sum {n : ℕ} (u : ℝ × ℝ) (C : Fin n → ℝ × ℝ) :
    det u (∑ j, C j) = ∑ j, det u (C j) := by
  simp only [det, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_sub_distrib]

/-- Finite sums commute with division by a fixed real. -/
theorem sum_div_aux {n : ℕ} (f : Fin n → ℝ) (d : ℝ) :
    ∑ j, f j / d = (∑ j, f j) / d := by
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]

/-- Child-norm bound from a positive decomposition with unit sums, for any
subadditive, absolutely homogeneous `N`. -/
theorem norm_bound {n : ℕ} (A F : ℝ × ℝ) (C : Fin n → ℝ × ℝ) (a b : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hC : ∀ j, C j = b j • F - a j • A)
    (hsa : ∑ j, a j = 1) (hsb : ∑ j, b j = 1)
    (N : ℝ × ℝ → ℝ) (hadd : ∀ x y, N (x + y) ≤ N x + N y)
    (hsmul : ∀ (c : ℝ) x, N (c • x) = |c| * N x) :
    ∑ j, N (C j) ≤ N F + N A := by
  have key : ∀ j, N (C j) ≤ b j * N F + a j * N A := by
    intro j
    rw [hC j, sub_eq_add_neg, ← neg_smul]
    calc N (b j • F + (-a j) • A) ≤ N (b j • F) + N ((-a j) • A) := hadd _ _
      _ = b j * N F + a j * N A := by
        rw [hsmul, hsmul, abs_neg, abs_of_nonneg (hb j), abs_of_nonneg (ha j)]
  calc ∑ j, N (C j) ≤ ∑ j, (b j * N F + a j * N A) :=
        Finset.sum_le_sum (fun j _ => key j)
    _ = N F + N A := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsa, hsb,
          one_mul, one_mul]

/-- Scope: the linear-algebra content of Lemma `cone`.
Assume `det A F > 0`, `∑ C j = F - A`, and that every `C j` lies strictly in the
sector from `F` to `-A`, that is `det F (C j) > 0` and `det (C j) (-A) > 0`.
Then the explicit coefficients
`a j = det F (C j) / det A F` and `b j = det A (C j) / det A F`
are positive and satisfy `C j = b j • F - a j • A` and `∑ a = ∑ b = 1`.
The determinants `det A (C j)` are positive and sum to `det A F`.
For every subadditive, absolutely homogeneous `N` we have
`∑ N (C j) ≤ N F + N A`. -/
theorem cone_factors {n : ℕ} (A F : ℝ × ℝ) (C : Fin n → ℝ × ℝ)
    (hAF : 0 < det A F) (hsum : ∑ j, C j = F - A)
    (hF : ∀ j, 0 < det F (C j)) (hA' : ∀ j, 0 < det (C j) (-A)) :
    ∃ a b : Fin n → ℝ,
      (∀ j, a j = det F (C j) / det A F) ∧ (∀ j, b j = det A (C j) / det A F) ∧
      (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧
      (∀ j, C j = b j • F - a j • A) ∧
      ∑ j, a j = 1 ∧ ∑ j, b j = 1 ∧
      (∀ j, 0 < det A (C j)) ∧ ∑ j, det A (C j) = det A F ∧
      (∀ N : ℝ × ℝ → ℝ, (∀ x y, N (x + y) ≤ N x + N y) →
        (∀ (c : ℝ) x, N (c • x) = |c| * N x) → ∑ j, N (C j) ≤ N F + N A) := by
  have hD : det A F ≠ 0 := ne_of_gt hAF
  have hA : ∀ j, 0 < det A (C j) := by
    intro j
    have h := hA' j
    have e : det (C j) (-A) = det A (C j) := by
      simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
    rw [e] at h
    exact h
  set a : Fin n → ℝ := fun j => det F (C j) / det A F with ha_def
  set b : Fin n → ℝ := fun j => det A (C j) / det A F with hb_def
  have hapos : ∀ j, 0 < a j := fun j => div_pos (hF j) hAF
  have hbpos : ∀ j, 0 < b j := fun j => div_pos (hA j) hAF
  have hdec : ∀ j, C j = b j • F - a j • A := by
    intro j
    ext
    · simp only [ha_def, hb_def, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hD]
      simp only [det]; ring
    · simp only [ha_def, hb_def, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hD]
      simp only [det]; ring
  have hsa : ∑ j, a j = 1 := by
    show ∑ j, det F (C j) / det A F = 1
    rw [sum_div_aux, ← det_sum, hsum, div_eq_one_iff_eq hD]
    simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
  have hsb : ∑ j, b j = 1 := by
    show ∑ j, det A (C j) / det A F = 1
    rw [sum_div_aux, ← det_sum, hsum, div_eq_one_iff_eq hD]
    simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
  have hdet : ∑ j, det A (C j) = det A F := by
    rw [← det_sum, hsum]
    simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨a, b, fun j => rfl, fun j => rfl, hapos, hbpos, hdec, hsa, hsb, hA, hdet, ?_⟩
  intro N hadd hsmul
  exact norm_bound A F C a b (fun j => le_of_lt (hapos j)) (fun j => le_of_lt (hbpos j))
    hdec hsa hsb N hadd hsmul

/-- Scope: instance of the child-norm bound for the norm Mathlib puts on
`ℝ × ℝ`, under the hypotheses of `cone_factors`. -/
theorem cone_norm_bound {n : ℕ} (A F : ℝ × ℝ) (C : Fin n → ℝ × ℝ)
    (hAF : 0 < det A F) (hsum : ∑ j, C j = F - A)
    (hF : ∀ j, 0 < det F (C j)) (hA' : ∀ j, 0 < det (C j) (-A)) :
    ∑ j, ‖C j‖ ≤ ‖F‖ + ‖A‖ := by
  obtain ⟨a, b, -, -, -, -, -, -, -, -, -, hN⟩ := cone_factors A F C hAF hsum hF hA'
  exact hN (fun x => ‖x‖) (fun x y => norm_add_le x y)
    (fun c x => by simp only [norm_smul, Real.norm_eq_abs])

end MassConeFactors

#print axioms MassConeFactors.cone_factors
#print axioms MassConeFactors.norm_bound
#print axioms MassConeFactors.cone_norm_bound
