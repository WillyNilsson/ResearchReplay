import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MQPermutedHist

/-!
# MQComparisonInput: certificate interface for comparing two passing outcomes

`PairData x A ξ` bundles one finite certificate:
* a coordinate size `d`, with index type `Fin d`;
* a permutation, the arrays `F F' a p q` and the integer profile labels `f g`;
* the pointwise far-bin bound and the shifted histogram estimates of the
  original pair;
* the mass and projection hypotheses used in `MQPermutedHist`;
* the budget `2 * A * α * K ≤ ξ / 2`;
* the approximation `|x - ∑ F * (W F')| ≤ ξ / 2`.

The certificate does not contain `|x| ≤ ξ`. It also does not assume that the
ungrouped (permuted) overlap is small. That overlap bound is derived from the
histogram estimates by `MQPermutedHist.permuted_pairing_bound`.

As in `MQHist`, the far-bin estimate and the shifted-overlap bounds are background
hypotheses. In the manuscript they come from translation invariance of the label
sets and from the `ℓ₁` errors. Here they are carried as data fields of the
certificate.
-/

namespace MQComparisonInput

open Finset

/-- Finite certificate for the cross-pairing estimate of a real number `x`. -/
structure PairData (x A ξ : ℝ) where
  d : ℕ
  perm : Equiv.Perm (Fin d)
  F : Fin d → ℝ
  F' : Fin d → ℝ
  a : Fin d → ℝ
  p : Fin d → ℝ
  q : Fin d → ℝ
  K : ℝ
  α : ℝ
  s : ℝ
  f : Fin d → ℤ
  g : Fin d → ℤ
  b : ℕ
  δ : ℝ
  ρ : ℝ
  ρ' : ℝ
  hp : ∀ γ, 0 ≤ p γ
  hq : ∀ γ, 0 ≤ q γ
  hp1 : ∑ γ, p γ = 1
  hq1 : ∑ γ, q γ = 1
  hb : 1 ≤ b
  hfar : ∀ γ, (b : ℤ) < |f γ - g (perm.symm γ)| →
    min (p γ) (q (perm.symm γ)) ≤ max (p γ) (q (perm.symm γ)) / 2 ^ b
  hov : ∀ k : ℤ, -(b : ℤ) ≤ k → k ≤ b →
    MQHist.shiftOverlap p q f g k ≤ δ + ρ + ρ'
  hbs : 2 / 2 ^ b ≤ s / 2
  hδ : δ ≤ s / (6 * (2 * b + 1))
  hρ : ρ ≤ δ
  hρ' : ρ' ≤ δ
  hA : 0 ≤ A
  hK : 0 ≤ K
  hα : 0 ≤ α
  ha : ∀ γ, |a γ| ≤ K
  hF : ∑ γ, F γ ^ 2 ≤ A ^ 2
  hF' : ∑ γ, F' γ ^ 2 ≤ A ^ 2
  hFproj : ∀ B : Finset (Fin d), ∑ γ ∈ B, p γ ≤ s → ∑ γ ∈ B, F γ ^ 2 ≤ α ^ 2
  hF'proj : ∀ B : Finset (Fin d), ∑ γ ∈ B, q γ ≤ s → ∑ γ ∈ B, F' γ ^ 2 ≤ α ^ 2
  hbudget : 2 * A * α * K ≤ ξ / 2
  happrox : |x - ∑ γ, F γ * MQFlat.wperm perm a F' γ| ≤ ξ / 2

-- Scope: from any certificate `PairData x A ξ` (any dimension), derive `|x| ≤ ξ`.
-- The pairing bound `|∑ F * W F'| ≤ 2 A α K` comes from the checked histogram and
-- permutation result `MQPermutedHist.permuted_pairing_bound`.
theorem abs_le_of_pairData {x A ξ : ℝ} (h : Nonempty (PairData x A ξ)) : |x| ≤ ξ := by
  obtain ⟨D⟩ := h
  have hpair := MQPermutedHist.permuted_pairing_bound D.perm D.F D.F' D.a D.p D.q
    A D.K D.α D.s D.hp D.hq D.hp1 D.hq1 D.f D.g D.b D.hb D.δ D.ρ D.ρ' D.hfar D.hov
    D.hbs D.hδ D.hρ D.hρ' D.hA D.hK D.hα D.ha D.hF D.hF' D.hFproj D.hF'proj
  have h1 := abs_sub_abs_le_abs_sub x
    (∑ γ, D.F γ * MQFlat.wperm D.perm D.a D.F' γ)
  have h2 := D.hbudget
  have h3 := D.happrox
  linarith

end MQComparisonInput

#print axioms MQComparisonInput.abs_le_of_pairData
