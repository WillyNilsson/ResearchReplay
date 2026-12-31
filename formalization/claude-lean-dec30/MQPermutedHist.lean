import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MQHist
import MQFlat

/-!
# MQPermutedHist: histogram overlap estimate for permuted probabilities

This module combines `MQHist.bincompare` with `MQFlat.weighted_perm_pairing_bound`.

* `hist_perm` and `shiftOverlap_perm` show that the histogram and the shifted
  overlap do not change when `q` and its label `g` are permuted together into
  `q ∘ π⁻¹` and `g ∘ π⁻¹`. The proof reindexes the finite sum explicitly.
* `permuted_bincompare` bounds `∑ γ, min (p γ) (q (π.symm γ))`. It uses the
  shifted-histogram bounds of the *original* pair `(p,f)`, `(q,g)` and the
  pointwise far-bin estimate for the permuted pair.
* `permuted_overlap_le` applies the numerical budget to obtain the bound `≤ s`.
* `permuted_pairing_bound` gives the explicit norm estimate
  `|⟨F, W F'⟩| ≤ 2 A α K`. No small ungrouped overlap is assumed.

Background hypotheses, as in `MQHist`, are the following.
* The pointwise far-bin estimate (`hfar`).
* The shifted histogram overlap bounds (`hov`). In the manuscript these come from
  translation invariance of the label sets and from the `ℓ₁` errors.
-/

namespace MQPermutedHist

open Finset

section Hist

variable {Γ : Type*} [Fintype Γ]

/-- The histogram is unchanged under the simultaneous permutation `(q, g) ↦ (q ∘ π⁻¹, g ∘ π⁻¹)`. -/
theorem hist_perm (π : Equiv.Perm Γ) (q : Γ → ℝ) (g : Γ → ℤ) (k : ℤ) :
    MQHist.hist (fun γ => q (π.symm γ)) (fun γ => g (π.symm γ)) k = MQHist.hist q g k := by
  unfold MQHist.hist
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Equiv.sum_comp π.symm (fun γ => if g γ = k then q γ else 0)

/-- The shifted overlap is unchanged under the simultaneous permutation of `q` and `g`. -/
theorem shiftOverlap_perm (π : Equiv.Perm Γ) (p q : Γ → ℝ) (f g : Γ → ℤ) (d : ℤ) :
    MQHist.shiftOverlap p (fun γ => q (π.symm γ)) f (fun γ => g (π.symm γ)) d
      = MQHist.shiftOverlap p q f g d := by
  unfold MQHist.shiftOverlap
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [hist_perm]

/-- `bincompare` for the permuted pair, using the histogram bounds of the original pair. -/
theorem permuted_bincompare (π : Equiv.Perm Γ) (p q : Γ → ℝ)
    (hp : ∀ γ, 0 ≤ p γ) (hq : ∀ γ, 0 ≤ q γ)
    (hp1 : ∑ γ, p γ = 1) (hq1 : ∑ γ, q γ = 1)
    (f g : Γ → ℤ) (b : ℕ) (hb : 1 ≤ b) (δ ρ ρ' : ℝ)
    (hfar : ∀ γ, (b : ℤ) < |f γ - g (π.symm γ)| →
      min (p γ) (q (π.symm γ)) ≤ max (p γ) (q (π.symm γ)) / 2 ^ b)
    (hov : ∀ d : ℤ, -(b : ℤ) ≤ d → d ≤ b →
      MQHist.shiftOverlap p q f g d ≤ δ + ρ + ρ') :
    ∑ γ, min (p γ) (q (π.symm γ)) ≤ 2 / 2 ^ b + (2 * b + 1) * (δ + ρ + ρ') := by
  have hq' : ∀ γ, 0 ≤ q (π.symm γ) := fun γ => hq _
  have hq1' : ∑ γ, q (π.symm γ) = 1 := by
    rw [Equiv.sum_comp π.symm q]
    exact hq1
  exact MQHist.bincompare p (fun γ => q (π.symm γ)) hp hq' hp1 hq1' f
    (fun γ => g (π.symm γ)) b hb δ ρ ρ' hfar
    (fun d h1 h2 => by rw [shiftOverlap_perm]; exact hov d h1 h2)

/-- Numerical budget: the overlap of `p` with the permuted `q` is at most `s`. -/
theorem permuted_overlap_le (π : Equiv.Perm Γ) (p q : Γ → ℝ)
    (hp : ∀ γ, 0 ≤ p γ) (hq : ∀ γ, 0 ≤ q γ)
    (hp1 : ∑ γ, p γ = 1) (hq1 : ∑ γ, q γ = 1)
    (f g : Γ → ℤ) (b : ℕ) (hb : 1 ≤ b) (δ ρ ρ' : ℝ)
    (hfar : ∀ γ, (b : ℤ) < |f γ - g (π.symm γ)| →
      min (p γ) (q (π.symm γ)) ≤ max (p γ) (q (π.symm γ)) / 2 ^ b)
    (hov : ∀ d : ℤ, -(b : ℤ) ≤ d → d ≤ b →
      MQHist.shiftOverlap p q f g d ≤ δ + ρ + ρ')
    (s : ℝ) (hbs : 2 / 2 ^ b ≤ s / 2) (hδ : δ ≤ s / (6 * (2 * b + 1)))
    (hρ : ρ ≤ δ) (hρ' : ρ' ≤ δ) :
    ∑ γ, min (p γ) (q (π.symm γ)) ≤ s := by
  have htot := permuted_bincompare π p q hp hq hp1 hq1 f g b hb δ ρ ρ' hfar hov
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hB : (0 : ℝ) < 6 * (2 * b + 1) := by linarith
  have hδ' : δ * (6 * (2 * b + 1)) ≤ s := (le_div_iff₀ hB).mp hδ
  have hB' : (0 : ℝ) ≤ 2 * b + 1 := by linarith
  have hm : (2 * b + 1 : ℝ) * (δ + ρ + ρ') ≤ (2 * b + 1) * (3 * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hB'
  have he : (2 * b + 1 : ℝ) * (3 * δ) = δ * (6 * (2 * b + 1)) / 2 := by ring
  linarith

end Hist

section Pairing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Scope: explicit weighted permutation pairing bound `|⟨F, W F'⟩| ≤ 2 A α K`.
-- The hypotheses are the histogram bounds for the original pair, the pointwise far-bin
-- estimate for the permuted pair and the numerical budget. The overlap `≤ s` is derived.
theorem permuted_pairing_bound (π : Equiv.Perm ι) (F F' a p q : ι → ℝ)
    (A K α s : ℝ)
    (hp : ∀ γ, 0 ≤ p γ) (hq : ∀ γ, 0 ≤ q γ)
    (hp1 : ∑ γ, p γ = 1) (hq1 : ∑ γ, q γ = 1)
    (f g : ι → ℤ) (b : ℕ) (hb : 1 ≤ b) (δ ρ ρ' : ℝ)
    (hfar : ∀ γ, (b : ℤ) < |f γ - g (π.symm γ)| →
      min (p γ) (q (π.symm γ)) ≤ max (p γ) (q (π.symm γ)) / 2 ^ b)
    (hov : ∀ d : ℤ, -(b : ℤ) ≤ d → d ≤ b →
      MQHist.shiftOverlap p q f g d ≤ δ + ρ + ρ')
    (hbs : 2 / 2 ^ b ≤ s / 2) (hδ : δ ≤ s / (6 * (2 * b + 1)))
    (hρ : ρ ≤ δ) (hρ' : ρ' ≤ δ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (ha : ∀ γ, |a γ| ≤ K)
    (hF : ∑ γ, F γ ^ 2 ≤ A ^ 2) (hF' : ∑ γ, F' γ ^ 2 ≤ A ^ 2)
    (hFproj : ∀ B : Finset ι, ∑ γ ∈ B, p γ ≤ s → ∑ γ ∈ B, F γ ^ 2 ≤ α ^ 2)
    (hF'proj : ∀ B : Finset ι, ∑ γ ∈ B, q γ ≤ s → ∑ γ ∈ B, F' γ ^ 2 ≤ α ^ 2) :
    |∑ x, F x * MQFlat.wperm π a F' x| ≤ 2 * A * α * K := by
  have hovs := permuted_overlap_le π p q hp hq hp1 hq1 f g b hb δ ρ ρ' hfar hov
    s hbs hδ hρ hρ'
  exact MQFlat.weighted_perm_pairing_bound π F F' a p q A K α s hp hq hA hK hα ha
    hF hF' hFproj hF'proj hovs

end Pairing

end MQPermutedHist

#print axioms MQPermutedHist.hist_perm
#print axioms MQPermutedHist.shiftOverlap_perm
#print axioms MQPermutedHist.permuted_bincompare
#print axioms MQPermutedHist.permuted_overlap_le
#print axioms MQPermutedHist.permuted_pairing_bound
