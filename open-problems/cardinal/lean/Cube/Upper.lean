import Cube.Weight
import Cube.Normals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The minimum cardinality and an unconditional explicit upper bound. -/

namespace Cube

open Finset Rounding
open scoped Classical

noncomputable section

/-- The arithmetic scale appearing in the upper bound. -/
def scale (n : ℕ) : ℝ := (2 : ℝ)^n / Real.sqrt n

theorem one_le_scale {n : ℕ} (hn : 0 < n) : 1 ≤ scale n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := Real.sqrt_pos.mpr hn'
  rw [scale, le_div_iff₀ hp, one_mul]
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n : ℝ) < 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  exact (Real.sqrt_le_iff.mpr ⟨hn'.le, by nlinarith⟩ : Real.sqrt n ≤ n).trans h₂.le

theorem scale_sq {n : ℕ} (hn : 0 < n) : (2 ^ n)^2 ≤ n * ⌈scale n⌉₊ ^ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he := (div_le_iff₀ (Real.sqrt_pos.mpr hn')).mp (Nat.le_ceil (scale n))
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow, Real.sq_sqrt hn'.le, mul_comm] at hs
  exact_mod_cast hs

/-- The points and the atomic isometric embedding both exist on a finite
subset of the ordinary integer lattice with its sup metric. -/
theorem lattice_upper (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    ∃ (M : Finset (Grid ι)) (A : M → ι → ℝ), Isometric A ∧ (0 : Grid ι) ∈ M ∧
      (M.card : ℝ) ≤ (40 * scale (Fintype.card ι)) ^ Fintype.card ι := by
  let n := Fintype.card ι
  let r := ⌈scale n⌉₊
  have hn : 0 < n := Fintype.card_pos
  have hm := states_stable ι r (scale_sq hn)
  obtain ⟨A, ha⟩ := hm.isometry (has_axes ι) (has_signs ι)
  refine ⟨_, A, ha, hm.origin, ?_⟩
  have hl := one_le_scale hn
  have hr : (r : ℝ) < scale n + 1 := Nat.ceil_lt_add_one (by linarith)
  have he : (8 : ℝ) * (r + 3 : ℝ) ≤ 40 * scale n := by linarith
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he n)
  exact_mod_cast card_states ι (by omega : 0 < r + 3)

/-- Possible ground space cardinalities for a linear isometric embedding. -/
def Feasible (ι : Type) [Fintype ι] (m : ℕ) : Prop :=
  ∃ (M : Type) (_d : MetricSpace M) (_F : Fintype M) (_N : Nonempty M),
    Fintype.card M = m ∧ ∃ A : M → ι → ℝ, Isometric A

theorem exists_feasible (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ m, Feasible ι m ∧ (m : ℝ) ≤ (40 * scale (Fintype.card ι)) ^ Fintype.card ι := by
  obtain ⟨M, A, ha, hm, hu⟩ := lattice_upper ι
  exact ⟨_, ⟨M, inferInstance, inferInstance, ⟨⟨0, hm⟩⟩, Fintype.card_coe M, A, ha⟩, hu⟩

theorem nonempty_feasible (ι : Type) [Fintype ι] [Nonempty ι] : ∃ m, Feasible ι m :=
  (exists_feasible ι).imp fun _ h => h.1

def minCard (ι : Type) [Fintype ι] [Nonempty ι] : ℕ := Nat.find (nonempty_feasible ι)

theorem minCard_feasible (ι : Type) [Fintype ι] [Nonempty ι] :
    Feasible ι (minCard ι) := Nat.find_spec (nonempty_feasible ι)

theorem minCard_le {ι : Type} [Fintype ι] [Nonempty ι] {m : ℕ} (hm : Feasible ι m) :
    minCard ι ≤ m := Nat.find_min' (nonempty_feasible ι) hm

theorem minCard_upper (ι : Type) [Fintype ι] [Nonempty ι] :
    (minCard ι : ℝ) ≤ (40 * scale (Fintype.card ι)) ^ Fintype.card ι := by
  obtain ⟨m, hm, hu⟩ := exists_feasible ι
  exact (Nat.cast_le.mpr (minCard_le hm)).trans hu

theorem minCard_count {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (o : ι) (t : ℕ) :
    (chambers (normals o)).card ≤ minCard ι * 2 ^ (t + 2 * Fintype.card ι)
      + 4 * densePairs (normals o) t := by
  obtain ⟨M, d, F, N, he, A, ha⟩ := minCard_feasible ι
  rw [← he]
  exact ha.chamber_bound o t

end
end Cube
