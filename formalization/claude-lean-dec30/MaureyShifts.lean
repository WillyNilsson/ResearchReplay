import MaureySlotPairing
import Mathlib.Data.Int.Interval

open scoped BigOperators

namespace Maurey

/-- All offsets of a group of size n. -/
def offsets (n : ℕ) : Finset ℤ := Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1)

/-- The offsets for which the test site s acquires occupied rank in [1,n]. -/
def activeOffsets (n : ℕ) (s : ℤ) : Finset ℤ :=
  Finset.Icc (1 - s) ((n : ℤ) - s)

theorem mem_activeOffsets {n : ℕ} {s h : ℤ} :
    h ∈ activeOffsets n s ↔ 1 ≤ s + h ∧ s + h ≤ (n : ℤ) := by
  simp only [activeOffsets, Finset.mem_Icc]
  omega

theorem activeOffsets_subset_offsets {n : ℕ} {s : ℤ} (hs₁ : 1 ≤ s) (hs₂ : s ≤ (n : ℤ)) :
    activeOffsets n s ⊆ offsets n := by
  intro h hh
  rw [mem_activeOffsets] at hh
  simp only [offsets, Finset.mem_Icc]
  omega

theorem card_activeOffsets (n : ℕ) (s : ℤ) : (activeOffsets n s).card = n := by
  rw [activeOffsets, Int.card_Icc]
  omega

theorem card_offsets (n : ℕ) : (offsets n).card = 2 * n - 1 := by
  rw [offsets, Int.card_Icc]
  omega

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At fixed group size and draw, all legal shifts have equal marginal
mass. Outcomes may carry arbitrary additional random data in the fiber
over that shift. -/
def UniformOffsetMarginal (law : FiniteLaw Ω) (n : ℕ) (offset : Ω → ℤ) : Prop :=
  ∀ h ∈ offsets n,
    (∑ t ∈ Finset.univ.filter (fun t => offset t = h), law.weight t) =
      1 / (2 * (n : ℝ) - 1)

namespace SlotRow

theorem activation_eq_of_uniform_offsets (r : SlotRow Ω E) {n : ℕ} {s : ℤ}
    (hs₁ : 1 ≤ s) (hs₂ : s ≤ (n : ℤ))
    (offset : Ω → ℤ) (hunif : UniformOffsetMarginal r.law n offset)
    (hocc : ∀ t, r.occupied t = true ↔ 1 ≤ s + offset t ∧ s + offset t ≤ (n : ℤ)) :
    r.activation = (n : ℝ) / (2 * (n : ℝ) - 1) := by
  have hevents : r.events = Finset.univ.filter (fun t => offset t ∈ activeOffsets n s) := by
    ext t
    simp only [events, Finset.mem_filter, Finset.mem_univ, true_and, hocc, mem_activeOffsets]
  rw [activation, hevents,
    ← Finset.sum_fiberwise_eq_sum_filter Finset.univ (activeOffsets n s) offset r.law.weight]
  calc
    _ = ∑ h ∈ activeOffsets n s, (1 / (2 * (n : ℝ) - 1)) := by
      exact Finset.sum_congr rfl fun h hh => hunif h (activeOffsets_subset_offsets hs₁ hs₂ hh)
    _ = _ := by simp [card_activeOffsets, nsmul_eq_mul, div_eq_mul_inv]

/-- The probability required by the slot bound follows from counts of
integer shifts, including the case of a one-site group. -/
theorem half_le_activation_of_uniform_offsets (r : SlotRow Ω E) {n : ℕ} {s : ℤ}
    (hs₁ : 1 ≤ s) (hs₂ : s ≤ (n : ℤ))
    (offset : Ω → ℤ) (hunif : UniformOffsetMarginal r.law n offset)
    (hocc : ∀ t, r.occupied t = true ↔ 1 ≤ s + offset t ∧ s + offset t ≤ (n : ℤ)) :
    (1 / 2 : ℝ) ≤ r.activation := by
  rw [r.activation_eq_of_uniform_offsets hs₁ hs₂ offset hunif hocc]
  have hn : (1 : ℝ) ≤ n := by
    have hn' : 1 ≤ n := by omega
    exact_mod_cast hn'
  apply (le_div_iff₀ (by linarith : 0 < 2 * (n : ℝ) - 1)).mpr
  linarith

/-- Within the occupied fiber, each possible rank has conditional mass
exactly 1/n. -/
theorem conditional_rank_of_uniform_offsets (r : SlotRow Ω E) {n : ℕ} {s j : ℤ}
    (hs₁ : 1 ≤ s) (hs₂ : s ≤ (n : ℤ)) (hj₁ : 1 ≤ j) (hj₂ : j ≤ (n : ℤ))
    (offset : Ω → ℤ) (hunif : UniformOffsetMarginal r.law n offset)
    (hocc : ∀ t, r.occupied t = true ↔ 1 ≤ s + offset t ∧ s + offset t ≤ (n : ℤ)) :
    (∑ t ∈ Finset.univ.filter (fun t => s + offset t = j), r.law.weight t) / r.activation =
      1 / (n : ℝ) := by
  have hfilter : Finset.univ.filter (fun t => s + offset t = j) =
      Finset.univ.filter (fun t => offset t = j - s) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hactive : j - s ∈ activeOffsets n s := by
    rw [mem_activeOffsets]
    omega
  have hn : (1 : ℝ) ≤ n := by
    have hn' : 1 ≤ n := by omega
    exact_mod_cast hn'
  rw [hfilter, hunif _ (activeOffsets_subset_offsets hs₁ hs₂ hactive),
    r.activation_eq_of_uniform_offsets hs₁ hs₂ offset hunif hocc]
  have hp : (0 : ℝ) < n := by linarith
  have hden : 0 < 2 * (n : ℝ) - 1 := by linarith
  field_simp [hp.ne', hden.ne']

end SlotRow

#print axioms SlotRow.activation_eq_of_uniform_offsets
#print axioms SlotRow.half_le_activation_of_uniform_offsets
#print axioms SlotRow.conditional_rank_of_uniform_offsets

end Maurey
