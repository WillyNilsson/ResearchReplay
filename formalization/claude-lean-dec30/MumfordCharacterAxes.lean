import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Module: MumfordCharacterAxes
-- Scope: an elementary model of the "character orthogonality gives each
-- individual axis" step in the CM product argument. The quadratic characters
-- are modelled as functions χ i : G → ℚ that are multiplicative, take the
-- value 1 at the identity and square to 1. Character theory is not used.
-- The only relation assumed between the characters is that they are pairwise
-- distinct (injectivity of i ↦ χ i).

namespace MumfordCharacterAxes

open Finset

variable {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A rational "quadratic character": multiplicative, one at the identity,
squares to one. -/
def IsQuadChar (χ : G → ℚ) : Prop :=
  (∀ g h, χ (g * h) = χ g * χ h) ∧ χ 1 = 1 ∧ ∀ g, χ g * χ g = 1

-- Scope: exact rational orthogonality of pairwise distinct quadratic characters.
theorem orthogonality (χ : ι → G → ℚ) (hχ : ∀ i, IsQuadChar (χ i))
    (hinj : Function.Injective χ) (i j : ι) :
    ∑ g, χ i g * χ j g = if i = j then (Fintype.card G : ℚ) else 0 := by
  split_ifs with hij
  · subst hij
    simp [(hχ i).2.2]
  · have hex : ∃ h, χ i h ≠ χ j h := by
      by_contra hc
      apply hij
      apply hinj
      funext g
      by_contra hg
      exact hc ⟨g, hg⟩
    obtain ⟨h, hh⟩ := hex
    have hψ : χ i h * χ j h ≠ 1 := by
      intro e
      apply hh
      have hsq := (hχ j).2.2 h
      calc χ i h = χ i h * (χ j h * χ j h) := by rw [hsq, mul_one]
        _ = (χ i h * χ j h) * χ j h := by ring
        _ = χ j h := by rw [e, one_mul]
    have key : ∑ g, χ i g * χ j g = (χ i h * χ j h) * ∑ g, χ i g * χ j g := by
      calc ∑ g, χ i g * χ j g = ∑ g, χ i (h * g) * χ j (h * g) :=
            (Equiv.sum_comp (Equiv.mulLeft h) (fun g => χ i g * χ j g)).symm
        _ = ∑ g, (χ i h * χ j h) * (χ i g * χ j g) := by
            apply Finset.sum_congr rfl
            intro g _
            rw [(hχ i).1, (hχ j).1]
            ring
        _ = (χ i h * χ j h) * ∑ g, χ i g * χ j g := by rw [Finset.mul_sum]
    have hz : (χ i h * χ j h - 1) * ∑ g, χ i g * χ j g = 0 := by
      linear_combination -key
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hψ
    · exact h1

-- Scope: separation of axes. If every combination ∑ᵢ χ i g • v i lies in a
-- fixed ℚ-submodule S, then each v i lies in S.
theorem mem_of_combinations {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S : Submodule ℚ V) (χ : ι → G → ℚ) (hχ : ∀ i, IsQuadChar (χ i))
    (hinj : Function.Injective χ) (v : ι → V)
    (hS : ∀ g, ∑ i, χ i g • v i ∈ S) (j : ι) : v j ∈ S := by
  have hsum : ∑ g, χ j g • ∑ i, χ i g • v i ∈ S :=
    S.sum_mem (fun g _ => S.smul_mem _ (hS g))
  have hcalc : ∑ g, χ j g • ∑ i, χ i g • v i = (Fintype.card G : ℚ) • v j := by
    calc ∑ g, χ j g • ∑ i, χ i g • v i = ∑ g, ∑ i, (χ j g * χ i g) • v i := by
          apply Finset.sum_congr rfl
          intro g _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_smul]
      _ = ∑ i, ∑ g, (χ j g * χ i g) • v i := Finset.sum_comm
      _ = ∑ i, (∑ g, χ j g * χ i g) • v i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_smul]
      _ = ∑ i, (if j = i then (Fintype.card G : ℚ) else 0) • v i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [orthogonality χ hχ hinj j i]
      _ = (Fintype.card G : ℚ) • v j := by simp [ite_smul]
  have : Nonempty G := ⟨1⟩
  have hc : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (Fintype.card G : ℚ)⁻¹ • (∑ g, χ j g • ∑ i, χ i g • v i) = v j := by
    rw [hcalc, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [← e]
  exact S.smul_mem _ hsum

end MumfordCharacterAxes

#print axioms MumfordCharacterAxes.orthogonality
#print axioms MumfordCharacterAxes.mem_of_combinations
