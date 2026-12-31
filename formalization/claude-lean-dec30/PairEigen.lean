import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import PairLocal

/-!
# PairEigen

This file specializes `PairLocal.one_mem_of_local_on_images` to a common
commuting endomorphism `F`.

Setting:
* `E ⊆ End_K(U)` is a composition-closed subspace.
* Every element of `E` commutes with `F`.

Spectral hypothesis: every nonzero `F`-stable subspace of `U` contains a
nonzero eigenvector of `F`. Eigenvectors are written as `F v = a • v`.
This stands in for algebraic closedness of the coefficient field.

Conclusion: `1 ∈ E` iff each nonzero eigenvector of `F` is fixed by some
`A ∈ E`.

Proof outline. For `B ∈ E` the image `range (1 - B)` is `F`-stable, because
`B` commutes with `F`. If `1 - B ≠ 0` this image is nonzero. So it contains an
eigenvector, which is fixed by some `A ∈ E`. The rank argument is then the one
in `PairLocal`.
-/

namespace PairEigen

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- If `B` commutes with `F`, then `range (1 - B)` is `F`-stable. -/
theorem range_stable {F B : Module.End K U} (hBF : B * F = F * B) :
    ∀ w ∈ LinearMap.range ((1 : Module.End K U) - B),
      F w ∈ LinearMap.range ((1 : Module.End K U) - B) := by
  intro w hw
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw
  have hcomm : ((1 : Module.End K U) - B) * F = F * (1 - B) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hBF]
  refine LinearMap.mem_range.mpr ⟨F u, ?_⟩
  show (((1 : Module.End K U) - B) * F) u = (F * (1 - B)) u
  rw [hcomm]

-- Scope: eigenvector version of the local criterion.
-- Assumptions: E is composition closed and commutes with F, and every nonzero
-- F-stable subspace has a nonzero eigenvector of F.
-- Conclusion: 1 ∈ E iff every nonzero eigenvector of F is fixed by some A ∈ E.
theorem one_mem_iff_eigen (E : Submodule K (Module.End K U))
    (hm : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E)
    (F : Module.End K U)
    (hc : ∀ A ∈ E, A * F = F * A)
    (hspec : ∀ W : Submodule K U, W ≠ ⊥ → (∀ w ∈ W, F w ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∃ a : K, F v = a • v) :
    (1 : Module.End K U) ∈ E ↔
      ∀ (v : U) (a : K), v ≠ 0 → F v = a • v → ∃ A ∈ E, A v = v := by
  constructor
  · intro h1 v _ _ _
    exact ⟨1, h1, rfl⟩
  · intro hfix
    apply PairLocal.one_mem_of_local_on_images E hm
    intro B hB h0
    have hne : LinearMap.range ((1 : Module.End K U) - B) ≠ ⊥ :=
      fun h => h0 (LinearMap.range_eq_bot.mp h)
    obtain ⟨v, hvW, hv0, a, hFv⟩ :=
      hspec _ hne (range_stable (hc B hB))
    obtain ⟨A, hA, hAv⟩ := hfix v a hv0 hFv
    exact ⟨v, hvW, hv0, A, hA, hAv⟩

#print axioms PairEigen.one_mem_iff_eigen

end PairEigen
