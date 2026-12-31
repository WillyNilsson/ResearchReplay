import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MassWeighted

This file formalizes the last step of the proof of Theorem `main` in `bound.tex`.
That step derives the weighted bound
  `∑_i e^{-ti} h^i(E,F) ≤ D e^{2|t|} m_{-t}(E) m_t(F)`
from the bilinear bound (iii).

Abstraction used, which is stated as explicit hypotheses:
* `s : Finset ι` indexes the stable (semistable) factors `E_j` of `E`.
  Their phases are `φE j` and their masses are `mE j ≥ 0`.
* `u : Finset κ` indexes the factors `F_k` of `F`.
  Their phases are `φF k` and their masses are `mF k ≥ 0`.
* `I : Finset ℤ` is a finite set of degrees.
  `h j k i ≥ 0` is the graded Hom bound `h^i(E_j, F_k)`.
* `H i` is `h^i(E,F)`.
* The phase window: if `h j k i ≠ 0` then `0 ≤ φF k + i - φE j ≤ 2`.
* The bilinear bound on each pair: `∑_{i∈I} h j k i ≤ D * mE j * mF k`.
* Subadditivity coming from the long exact sequences:
  `H i ≤ ∑_j ∑_k h j k i`.

The weighted masses are `m_{-t}(E) = ∑_j e^{-t φE j} mE j` and
`m_t(F) = ∑_k e^{t φF k} mF k`.
-/

namespace MassWeighted

open Finset

/-- Scope: the final weighted mass–Hom bound of Theorem `main`. It is derived
from the bilinear bound on each pair of factors, the phase window and Hom
subadditivity over finite lists of factors. It holds for every real `t`. -/
theorem weighted_mass_hom_bound {ι κ : Type*}
    (s : Finset ι) (u : Finset κ) (I : Finset ℤ)
    (φE mE : ι → ℝ) (φF mF : κ → ℝ) (h : ι → κ → ℤ → ℝ) (H : ℤ → ℝ) (D : ℝ)
    (hh : ∀ j k i, 0 ≤ h j k i)
    (hphase : ∀ j ∈ s, ∀ k ∈ u, ∀ i ∈ I, h j k i ≠ 0 →
      0 ≤ φF k + (i : ℝ) - φE j ∧ φF k + (i : ℝ) - φE j ≤ 2)
    (hpair : ∀ j ∈ s, ∀ k ∈ u, ∑ i ∈ I, h j k i ≤ D * mE j * mF k)
    (hsub : ∀ i ∈ I, H i ≤ ∑ j ∈ s, ∑ k ∈ u, h j k i)
    (t : ℝ) :
    ∑ i ∈ I, Real.exp (-t * i) * H i ≤
      D * Real.exp (2 * |t|) *
        ((∑ j ∈ s, Real.exp (-t * φE j) * mE j) *
          (∑ k ∈ u, Real.exp (t * φF k) * mF k)) := by
  have step1 : ∑ i ∈ I, Real.exp (-t * i) * H i ≤
      ∑ i ∈ I, Real.exp (-t * i) * ∑ j ∈ s, ∑ k ∈ u, h j k i :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hsub i hi) (Real.exp_pos _).le
  have swap : ∑ i ∈ I, Real.exp (-t * i) * ∑ j ∈ s, ∑ k ∈ u, h j k i =
      ∑ j ∈ s, ∑ k ∈ u, ∑ i ∈ I, Real.exp (-t * i) * h j k i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  have key : ∀ j ∈ s, ∀ k ∈ u, ∀ i ∈ I,
      Real.exp (-t * i) * h j k i ≤
        Real.exp (2 * |t|) * Real.exp (-t * φE j) * Real.exp (t * φF k) * h j k i := by
    intro j hj k hk i hi
    by_cases h0 : h j k i = 0
    · simp [h0]
    · obtain ⟨a, b⟩ := hphase j hj k hk i hi h0
      have hexp : Real.exp (-t * i) ≤
          Real.exp (2 * |t|) * Real.exp (-t * φE j) * Real.exp (t * φF k) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rcases abs_cases t with ⟨ht, ht0⟩ | ⟨ht, ht0⟩
        · rw [ht]
          nlinarith [mul_nonneg ht0 a]
        · rw [ht]
          nlinarith [mul_nonneg (neg_nonneg.mpr ht0.le) (sub_nonneg.mpr b)]
      exact mul_le_mul_of_nonneg_right hexp (hh j k i)
  calc ∑ i ∈ I, Real.exp (-t * i) * H i
      ≤ ∑ i ∈ I, Real.exp (-t * i) * ∑ j ∈ s, ∑ k ∈ u, h j k i := step1
    _ = ∑ j ∈ s, ∑ k ∈ u, ∑ i ∈ I, Real.exp (-t * i) * h j k i := swap
    _ ≤ ∑ j ∈ s, ∑ k ∈ u, ∑ i ∈ I,
          Real.exp (2 * |t|) * Real.exp (-t * φE j) * Real.exp (t * φF k) * h j k i :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun i hi => key j hj k hk i hi
    _ = ∑ j ∈ s, ∑ k ∈ u,
          Real.exp (2 * |t|) * Real.exp (-t * φE j) * Real.exp (t * φF k) *
            ∑ i ∈ I, h j k i := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ j ∈ s, ∑ k ∈ u,
          Real.exp (2 * |t|) * Real.exp (-t * φE j) * Real.exp (t * φF k) *
            (D * mE j * mF k) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hpair j hj k hk)
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (Real.exp_pos _).le)
    _ = D * Real.exp (2 * |t|) *
        ((∑ j ∈ s, Real.exp (-t * φE j) * mE j) *
          (∑ k ∈ u, Real.exp (t * φF k) * mF k)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

end MassWeighted

#print axioms MassWeighted.weighted_mass_hom_bound
