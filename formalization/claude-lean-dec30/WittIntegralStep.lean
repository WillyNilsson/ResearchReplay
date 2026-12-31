-- Scope: the elementary integer-multiplier selection from the divergent case
-- (stability.tex lines 449–466, components.tex lines 295–310).
-- For lengths a = ‖z‖, b = ‖w‖ > 0 and 0 < δ < 1, the explicit ceilings
-- k = ⌈b/(δa)⌉ and l = ⌈δka/b⌉ are positive. They satisfy δka ≤ lb ≤ 2δka
-- and ka + lb ≤ (1+2δ)(1+1/δ)·max a b.
-- In addition, θ = lb/(ka) satisfies δ ≤ θ ≤ 2δ and k·a·θ = l·b.
-- This is the scalar part only: k z + l w = k‖z‖(x + θ y).
-- The geometric (lattice/vector) part is not formalized here.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace WittIntegralStep

theorem exists_multipliers (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ k = ⌈b / (δ * a)⌉₊ ∧ l = ⌈δ * (k:ℝ) * a / b⌉₊ ∧
      δ * (k:ℝ) * a ≤ (l:ℝ) * b ∧ (l:ℝ) * b ≤ 2 * δ * (k:ℝ) * a ∧
      (k:ℝ) * a + (l:ℝ) * b ≤ (1 + 2 * δ) * (1 + 1 / δ) * max a b ∧
      ∃ θ : ℝ, δ ≤ θ ∧ θ ≤ 2 * δ ∧ (k:ℝ) * a * θ = (l:ℝ) * b := by
  have hδa : 0 < δ * a := mul_pos hδ0 ha
  have hxpos : 0 < b / (δ * a) := div_pos hb hδa
  have hk1 : b / (δ * a) ≤ ((⌈b / (δ * a)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hk2 : ((⌈b / (δ * a)⌉₊ : ℕ) : ℝ) < b / (δ * a) + 1 :=
    Nat.ceil_lt_add_one hxpos.le
  have hkpos : 0 < ⌈b / (δ * a)⌉₊ := Nat.ceil_pos.mpr hxpos
  have hxa : b / (δ * a) * (δ * a) = b := div_mul_cancel₀ b (ne_of_gt hδa)
  set x : ℝ := b / (δ * a) with hx
  set k : ℕ := ⌈x⌉₊ with hkdef
  have hkR : (0:ℝ) < k := by exact_mod_cast hkpos
  have hbk : b ≤ δ * k * a := by
    have := mul_le_mul_of_nonneg_right hk1 hδa.le
    nlinarith
  have hy1 : 1 ≤ δ * k * a / b := by
    rw [le_div_iff₀ hb]; linarith
  have hl1 : δ * k * a / b ≤ ((⌈δ * (k:ℝ) * a / b⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hl2 : ((⌈δ * (k:ℝ) * a / b⌉₊ : ℕ) : ℝ) < δ * k * a / b + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hlpos : 0 < ⌈δ * (k:ℝ) * a / b⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hyb : δ * k * a / b * b = δ * k * a := div_mul_cancel₀ _ (ne_of_gt hb)
  set y : ℝ := δ * k * a / b with hy
  set l : ℕ := ⌈y⌉₊ with hldef
  have hlow : δ * k * a ≤ l * b := by
    have := mul_le_mul_of_nonneg_right hl1 hb.le
    nlinarith
  have hup : (l:ℝ) * b ≤ 2 * δ * k * a := by
    have := mul_lt_mul_of_pos_right hl2 hb
    nlinarith
  have hinvδ : δ * (1 / δ) = 1 := by field_simp
  have hxa' : x * a = b * (1 / δ) := by
    calc x * a = x * a * (δ * (1 / δ)) := by rw [hinvδ, mul_one]
      _ = (x * (δ * a)) * (1 / δ) := by ring
      _ = b * (1 / δ) := by rw [hxa]
  have hka : (k:ℝ) * a < b * (1 / δ) + a := by
    have := mul_lt_mul_of_pos_right hk2 ha
    nlinarith
  have hinvpos : 0 < 1 / δ := by
    rw [lt_div_iff₀ hδ0]; linarith
  have hbM : b * (1 / δ) ≤ max a b * (1 / δ) :=
    mul_le_mul_of_nonneg_right (le_max_right a b) hinvpos.le
  have haM : a ≤ max a b := le_max_left a b
  have h12 : (0:ℝ) ≤ 1 + 2 * δ := by linarith
  have h1 : (1 + 2 * δ) * ((k:ℝ) * a) ≤ (1 + 2 * δ) * (b * (1 / δ) + a) :=
    mul_le_mul_of_nonneg_left hka.le h12
  have h2 : (1 + 2 * δ) * (b * (1 / δ) + a)
      ≤ (1 + 2 * δ) * (max a b * (1 / δ) + max a b) :=
    mul_le_mul_of_nonneg_left (by linarith) h12
  have hkaPos : (0:ℝ) < k * a := mul_pos hkR ha
  refine ⟨k, l, hkpos, hlpos, rfl, rfl, hlow, hup, ?_, ?_⟩
  · have e : (1 + 2 * δ) * (1 + 1 / δ) * max a b
        = (1 + 2 * δ) * (max a b * (1 / δ) + max a b) := by ring
    rw [e]
    nlinarith
  · refine ⟨(l:ℝ) * b / ((k:ℝ) * a), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hkaPos]; linarith
    · rw [div_le_iff₀ hkaPos]; linarith
    · exact mul_div_cancel₀ _ (ne_of_gt hkaPos)

end WittIntegralStep

#print axioms WittIntegralStep.exists_multipliers
