import Perfect.Sums

/-!
One null set for all dilates of a perfect set.

The statements below use only standard mathlib definitions. The first is
Jung--Lai Conjecture 4.8 (also Jung--Lai--Mooroogen Conjecture 3.4).
The second proves a stronger form of the sufficient condition in Jung--Lai
Proposition 4.9. The third is the compact form with perfect intersections.
The last is the positive-measure version of Erdős's question restricted to
patterns whose closure is uncountable.
-/

open Set MeasureTheory
open scoped Pointwise

namespace PerfectCopies

theorem jung_lai {P : Set ℝ} (hP : Perfect P) (hp : P.Nonempty) :
    ∃ M : Set ℝ, IsSigmaCompact M ∧ volume M = 0 ∧
      ∀ r : ℝ, r ≠ 0 → P + r • M = univ :=
  sum_all hP hp volume

theorem uniform_intervals {P : Set ℝ} (hP : Perfect P) (hp : P.Nonempty)
    {B L : Set ℝ} (hB : IsCompact B) (hL : IsCompact L) (hl : 0 ∉ L) :
    ∃ K : Set ℝ, IsCompact K ∧ volume K = 0 ∧ ∀ r ∈ L, B ⊆ P + r • K :=
  sum_compact hP hp hB hL hl volume

theorem perfect_intersections {P : Set ℝ} (hP : Perfect P)
    (hp : P.Nonempty) (hc : IsCompact P)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hq : ∀ θ ∈ Q, θ.2 ≠ 0) :
    ∃ K : Set ℝ, IsCompact K ∧ volume K = 0 ∧
      ∀ θ ∈ Q, ∃ A : Set ℝ, Perfect A ∧ A.Nonempty ∧
        A ⊆ ((fun a : ℝ ↦ θ.1 + θ.2 * a) '' P) ∩ K :=
  compact_hits hP hp hc hQ hq volume

theorem uncountable_closure {A : Set ℝ} (hA : ¬ (closure A).Countable)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧ 1-ε < volume.real E ∧
      ∀ x t : ℝ, t ≠ 0 → ∃ a ∈ A, x+t*a ∉ E :=
  erdos_uncountable hA hε

#print axioms jung_lai
#print axioms uniform_intervals
#print axioms perfect_intersections
#print axioms uncountable_closure
#print axioms all_hits
#print axioms compact_hits
#print axioms sum_all

end PerfectCopies
