import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MarkovTilt
import MarkovResolvent

/-!
# MarkovLawComplete: the unconditional finite h-transform

We combine `MarkovResolvent` (existence, uniqueness and positivity of the solution of
the tilted resolvent equation under accessible killing) with `MarkovTilt` (the
h-transform algebra). Here a positive `v` is not assumed. It is constructed.

Notation bridge: `MarkovResolvent.Lop` sums over all `j`, including `j = i`.
`MarkovTilt.lam` sums over `j ≠ i`. With zero diagonal `q i i = 0`, the two
formulations of the linear system coincide (`Lop_eq_lam`).
-/

namespace MarkovLawComplete

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bridge between the two notations. Under zero diagonal, `Lop` equals the
`lam`-form of the system with sums over `j ≠ i`. -/
theorem Lop_eq_lam (q z : ι → ι → ℝ) (k τ v : ι → ℝ) (hdiag : ∀ i, q i i = 0) (i : ι) :
    MarkovResolvent.Lop q z k τ v i
      = (MarkovTilt.lam q k i + τ i) * v i - ∑ j ∈ univ.erase i, q i j * z i j * v j := by
  have h1 : ∑ j, q i j = ∑ j ∈ univ.erase i, q i j := by
    have := Finset.add_sum_erase univ (fun j => q i j) (mem_univ i)
    simp only [hdiag i, zero_add] at this
    exact this.symm
  have h2 : ∑ j, q i j * z i j * v j = ∑ j ∈ univ.erase i, q i j * z i j * v j := by
    have := Finset.add_sum_erase univ (fun j => q i j * z i j * v j) (mem_univ i)
    simp only [hdiag i, zero_mul, zero_add] at this
    exact this.symm
  rw [MarkovResolvent.Lop_apply, h1, h2]
  simp only [MarkovTilt.lam]

/-- Existence of a unique, strictly positive solution of `L v = h`. The empty state
space is handled separately. -/
theorem exists_pos_solution (q z : ι → ι → ℝ) (k τ h : ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hk : ∀ i, 0 ≤ k i) (hτ : ∀ i, 0 ≤ τ i)
    (hz0 : ∀ i j, 0 < z i j) (hz1 : ∀ i j, z i j ≤ 1) (hh : ∀ i, 0 ≤ h i)
    (hacc : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, 0 < q i j → j ∈ S) →
      ∃ i ∈ S, 0 < k i)
    (hacch : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, 0 < q i j → j ∈ S) →
      ∃ i ∈ S, 0 < h i) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, MarkovResolvent.Lop q z k τ v i = h i) ∧
      ∀ w, (∀ i, MarkovResolvent.Lop q z k τ w i = h i) → w = v := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => 1, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun w _ => funext fun i => isEmptyElim i⟩
  · haveI := hι
    obtain ⟨⟨v, hv, -, huniq⟩, hpos⟩ :=
      MarkovResolvent.tilted_killed_walk_resolvent q z k τ hq hk hτ hz0 hz1 hacc h hh
    exact ⟨v, hpos hacch v hv, fun i => by rw [hv], fun w hw => huniq w (funext hw)⟩

/- Scope: the unconditional finite h-transform of "Changing weights on paths".
The hypotheses are: rates `q ≥ 0` with zero diagonal, positive masses in detailed
balance, `k ≥ 0` with accessible killing, `h ≥ 0` accessible in the same sense,
`τ ≥ 0`, and symmetric `0 < z ≤ 1`. Under these hypotheses there exists a strictly
positive `v` which uniquely solves `(λ_i+τ_i)v_i - ∑_{j≠i} q_{ij} z_{ij} v_j = h_i`.
The transformed `(m', q', k')` then satisfy several properties. They obey detailed
balance and have exit rates `λ+τ`. They satisfy the full path identity
(weightidentity). They are nonnegative, `q'` has zero diagonal, and `m' > 0`.
Positive edges of `q'` coincide with those of `q`. Finally, the new killing `k'` is
accessible. -/
theorem h_transform_complete (m k h τ : ι → ℝ) (q z : ι → ι → ℝ)
    (hm : ∀ i, 0 < m i) (hq : ∀ i j, 0 ≤ q i j) (hdiag : ∀ i, q i i = 0)
    (hk : ∀ i, 0 ≤ k i) (hh : ∀ i, 0 ≤ h i) (hτ : ∀ i, 0 ≤ τ i)
    (hz0 : ∀ i j, 0 < z i j) (hz1 : ∀ i j, z i j ≤ 1)
    (hdb : ∀ i j, m i * q i j = m j * q j i)
    (hz : ∀ i j, z i j = z j i)
    (hacc : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, 0 < q i j → j ∈ S) →
      ∃ i ∈ S, 0 < k i)
    (hacch : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, 0 < q i j → j ∈ S) →
      ∃ i ∈ S, 0 < h i) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      (∀ i, (MarkovTilt.lam q k i + τ i) * v i
          - ∑ j ∈ univ.erase i, q i j * z i j * v j = h i) ∧
      (∀ w : ι → ℝ, (∀ i, (MarkovTilt.lam q k i + τ i) * w i
          - ∑ j ∈ univ.erase i, q i j * z i j * w j = h i) → w = v) ∧
      (∀ i j, MarkovTilt.mNew m v i * MarkovTilt.qNew q z v i j
          = MarkovTilt.mNew m v j * MarkovTilt.qNew q z v j i) ∧
      (∀ i, MarkovTilt.lam (MarkovTilt.qNew q z v) (MarkovTilt.kNew h v) i
          = MarkovTilt.lam q k i + τ i) ∧
      (∀ (i₀ : ι) (t₀ : ℝ) (rest : List (ι × ℝ)),
        MarkovTilt.pathWeight (MarkovTilt.mNew m v) (MarkovTilt.kNew h v)
            (MarkovTilt.kNew h v) (MarkovTilt.qNew q z v)
            (MarkovTilt.lam (MarkovTilt.qNew q z v) (MarkovTilt.kNew h v)) i₀ t₀ rest
          = MarkovTilt.pathWeight m h h (fun a b => q a b * z a b)
            (fun a => MarkovTilt.lam q k a + τ a) i₀ t₀ rest) ∧
      (∀ i j, 0 < MarkovTilt.qNew q z v i j ↔ 0 < q i j) ∧
      (∀ i j, 0 ≤ MarkovTilt.qNew q z v i j) ∧
      (∀ i, MarkovTilt.qNew q z v i i = 0) ∧
      (∀ i, 0 ≤ MarkovTilt.kNew h v i) ∧
      (∀ i, 0 < MarkovTilt.mNew m v i) ∧
      (∀ S : Set ι, S.Nonempty →
        (∀ i ∈ S, ∀ j, 0 < MarkovTilt.qNew q z v i j → j ∈ S) →
        ∃ i ∈ S, 0 < MarkovTilt.kNew h v i) := by
  obtain ⟨v, hv, hL, huniq⟩ :=
    exists_pos_solution q z k τ h hq hk hτ hz0 hz1 hh hacc hacch
  have hsys : ∀ i, (MarkovTilt.lam q k i + τ i) * v i
      - ∑ j ∈ univ.erase i, q i j * z i j * v j = h i := by
    intro i
    rw [← Lop_eq_lam q z k τ v hdiag i]
    exact hL i
  obtain ⟨A, B, C⟩ :=
    MarkovTilt.h_transform m k h τ v q z hm hq hk hh hτ hz0 hz1 hdb hz hv hsys
  have hiff : ∀ i j, 0 < MarkovTilt.qNew q z v i j ↔ 0 < q i j := by
    intro i j
    constructor
    · intro hp
      by_contra hc
      have h0 : q i j = 0 := le_antisymm (not_lt.mp hc) (hq i j)
      have : MarkovTilt.qNew q z v i j = 0 := by
        simp [MarkovTilt.qNew, h0]
      linarith
    · intro hp
      exact div_pos (mul_pos (mul_pos hp (hz0 i j)) (hv j)) (hv i)
  refine ⟨v, hv, hsys, ?_, A, B, C, hiff, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact huniq w (fun i => by rw [Lop_eq_lam q z k τ w hdiag i]; exact hw i)
  · intro i j
    exact div_nonneg (mul_nonneg (mul_nonneg (hq i j) (hz0 i j).le) (hv j).le) (hv i).le
  · intro i
    simp [MarkovTilt.qNew, hdiag i]
  · intro i
    exact div_nonneg (hh i) (hv i).le
  · intro i
    exact mul_pos (hm i) (pow_pos (hv i) 2)
  · intro S hS hcl
    obtain ⟨i, hi, hpos⟩ := hacch S hS (fun i hi j hqj => hcl i hi j ((hiff i j).mpr hqj))
    exact ⟨i, hi, div_pos hpos (hv i)⟩

/- Scope: the special case `h = k`. Accessibility of `h` is then exactly the
accessible-killing hypothesis on `k`, so no second accessibility assumption is
needed. -/
theorem h_transform_complete_self (m k τ : ι → ℝ) (q z : ι → ι → ℝ)
    (hm : ∀ i, 0 < m i) (hq : ∀ i j, 0 ≤ q i j) (hdiag : ∀ i, q i i = 0)
    (hk : ∀ i, 0 ≤ k i) (hτ : ∀ i, 0 ≤ τ i)
    (hz0 : ∀ i j, 0 < z i j) (hz1 : ∀ i j, z i j ≤ 1)
    (hdb : ∀ i j, m i * q i j = m j * q j i)
    (hz : ∀ i j, z i j = z j i)
    (hacc : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, 0 < q i j → j ∈ S) →
      ∃ i ∈ S, 0 < k i) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      (∀ i, (MarkovTilt.lam q k i + τ i) * v i
          - ∑ j ∈ univ.erase i, q i j * z i j * v j = k i) ∧
      (∀ i j, MarkovTilt.mNew m v i * MarkovTilt.qNew q z v i j
          = MarkovTilt.mNew m v j * MarkovTilt.qNew q z v j i) ∧
      (∀ i, MarkovTilt.lam (MarkovTilt.qNew q z v) (MarkovTilt.kNew k v) i
          = MarkovTilt.lam q k i + τ i) ∧
      (∀ (i₀ : ι) (t₀ : ℝ) (rest : List (ι × ℝ)),
        MarkovTilt.pathWeight (MarkovTilt.mNew m v) (MarkovTilt.kNew k v)
            (MarkovTilt.kNew k v) (MarkovTilt.qNew q z v)
            (MarkovTilt.lam (MarkovTilt.qNew q z v) (MarkovTilt.kNew k v)) i₀ t₀ rest
          = MarkovTilt.pathWeight m k k (fun a b => q a b * z a b)
            (fun a => MarkovTilt.lam q k a + τ a) i₀ t₀ rest) ∧
      (∀ S : Set ι, S.Nonempty →
        (∀ i ∈ S, ∀ j, 0 < MarkovTilt.qNew q z v i j → j ∈ S) →
        ∃ i ∈ S, 0 < MarkovTilt.kNew k v i) := by
  obtain ⟨v, hv, hsys, -, A, B, C, -, -, -, -, -, D⟩ :=
    h_transform_complete m k k τ q z hm hq hdiag hk hk hτ hz0 hz1 hdb hz hacc hacc
  exact ⟨v, hv, hsys, A, B, C, D⟩

end MarkovLawComplete

#print axioms MarkovLawComplete.h_transform_complete
#print axioms MarkovLawComplete.h_transform_complete_self
