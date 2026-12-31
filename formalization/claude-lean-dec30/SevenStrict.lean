-- Abstract cut argument from seven.tex, (1)-(4), with no geometry.
-- Three tensor factors are indexed by `i : Fin 3`. A multi-index is `k : Fin 3 → ℕ`.
-- `U i` lists the upper thresholds and `L i` lists the lower thresholds of factor `i`.
-- The padding conventions are hypotheses on the values:
--   each upper value is either in (0,1) or is a padding value > 1 (the "+∞" copies);
--   each lower value is either in (0,1) or is a padding value < 0 (the "-∞" copies).
-- The cut hypothesis is the abstract content of (1)-(3): for distinct positions i, j
-- and 0 < q < 1, every coefficient with upper ≤ q at i and lower ≥ q at j vanishes.
-- That the flag/quotient kernels are coordinate conditions in one tensor basis, as in
-- (2)-(3), is the geometric input. It is not formalized here; it enters only through
-- this hypothesis.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace SevenStrict

open Finset

/-- The cut-vanishing hypothesis: the coefficient vanishes whenever, for some distinct
positions `i ≠ j` and some `0 < q < 1`, the upper threshold at `i` is `≤ q` and the lower
threshold at `j` is `≥ q`. -/
def CutVanishing {R : Type*} [Zero R] (U L : Fin 3 → ℕ → ℝ)
    (c : (Fin 3 → ℕ) → R) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ∀ q : ℝ, 0 < q → q < 1 → ∀ k : Fin 3 → ℕ,
    U i (k i) ≤ q → q ≤ L j (k j) → c k = 0

-- Scope: (4). Under the padding conventions and the cut hypothesis, every nonzero
-- coefficient satisfies the strict inequality U_i[k_i] > L_j[k_j] for all i ≠ j.
theorem strict_of_cut {R : Type*} [Zero R] (U L : Fin 3 → ℕ → ℝ)
    (hU : ∀ i k, (0 < U i k ∧ U i k < 1) ∨ 1 < U i k)
    (hL : ∀ i k, (0 < L i k ∧ L i k < 1) ∨ L i k < 0)
    (c : (Fin 3 → ℕ) → R) (hcut : CutVanishing U L c)
    (k : Fin 3 → ℕ) (hk : c k ≠ 0) :
    ∀ i j : Fin 3, i ≠ j → L j (k j) < U i (k i) := by
  intro i j hij
  by_contra h
  have hle : U i (k i) ≤ L j (k j) := not_lt.mp h
  have hUpos : 0 < U i (k i) := by
    rcases hU i (k i) with ⟨h1, _⟩ | h1
    · exact h1
    · linarith
  have hLlt : L j (k j) < 1 := by
    rcases hL j (k j) with ⟨_, h2⟩ | h2
    · exact h2
    · linarith
  exact hk (hcut i j hij (U i (k i)) hUpos (by linarith) k le_rfl hle)

-- Scope: vanishing of the tensor. If every index triple fails some strict inequality
-- U_i[k_i] > L_j[k_j] with i ≠ j, then all coefficients vanish.
theorem coeff_zero {R : Type*} [Zero R] (U L : Fin 3 → ℕ → ℝ)
    (hU : ∀ i k, (0 < U i k ∧ U i k < 1) ∨ 1 < U i k)
    (hL : ∀ i k, (0 < L i k ∧ L i k < 1) ∨ L i k < 0)
    (c : (Fin 3 → ℕ) → R) (hcut : CutVanishing U L c)
    (hfail : ∀ k : Fin 3 → ℕ, ∃ i j : Fin 3, i ≠ j ∧ ¬ (L j (k j) < U i (k i))) :
    ∀ k, c k = 0 := by
  intro k
  by_contra hk
  obtain ⟨i, j, hij, hnot⟩ := hfail k
  exact hnot (strict_of_cut U L hU hL c hcut k hk i j hij)

-- Scope: the same vanishing for a finite formal expansion ω = Σ_{k ∈ S} c_k • e_k
-- in any module, with arbitrary "basis" vectors e_k.
theorem expansion_zero {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] (U L : Fin 3 → ℕ → ℝ)
    (hU : ∀ i k, (0 < U i k ∧ U i k < 1) ∨ 1 < U i k)
    (hL : ∀ i k, (0 < L i k ∧ L i k < 1) ∨ L i k < 0)
    (c : (Fin 3 → ℕ) → R) (hcut : CutVanishing U L c)
    (hfail : ∀ k : Fin 3 → ℕ, ∃ i j : Fin 3, i ≠ j ∧ ¬ (L j (k j) < U i (k i)))
    (e : (Fin 3 → ℕ) → M) (S : Finset (Fin 3 → ℕ)) :
    ∑ k ∈ S, c k • e k = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_zero U L hU hL c hcut hfail k, zero_smul]

end SevenStrict

#print axioms SevenStrict.strict_of_cut
#print axioms SevenStrict.coeff_zero
#print axioms SevenStrict.expansion_zero
