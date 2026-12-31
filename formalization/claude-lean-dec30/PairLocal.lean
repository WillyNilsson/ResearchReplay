import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# PairLocal

Local-to-global criterion for the identity in a composition-closed
subspace `E ⊆ End_K(U)`, with `U` finite-dimensional over an arbitrary field `K`.

Strategy (as suggested): replacing `B` by `A + B - A*B` gives
`1 - (A + B - A*B) = (1 - A) * (1 - B)`. Its kernel strictly contains `ker (1 - B)`
whenever `A` fixes a nonzero vector of `range (1 - B)`. The kernel dimension
is bounded by `dim U`, so after finitely many steps `1 - B = 0`.
-/

namespace PairLocal

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- One reduction step. The new element stays in `E`, and its kernel of
`1 - ·` has strictly larger dimension. -/
theorem step (E : Submodule K (Module.End K U))
    (hm : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E)
    {A B : Module.End K U} (hA : A ∈ E) (hB : B ∈ E) {v : U}
    (hv : v ∈ LinearMap.range (1 - B)) (hv0 : v ≠ 0) (hAv : A v = v) :
    A + B - A * B ∈ E ∧
      Module.finrank K (LinearMap.ker (1 - B)) <
        Module.finrank K (LinearMap.ker (1 - (A + B - A * B))) := by
  refine ⟨E.sub_mem (E.add_mem hA hB) (hm A hA B hB), ?_⟩
  have hfac : (1 : Module.End K U) - (A + B - A * B) = (1 - A) * (1 - B) := by
    noncomm_ring
  rw [hfac]
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hv
  refine ⟨fun x hx => ?_, w, ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hx ⊢
    show (1 - A) ((1 - B) x) = 0
    rw [hx, map_zero]
  · rw [LinearMap.mem_ker]
    show (1 - A) ((1 - B) w) = 0
    rw [hw]
    simp [hAv]
  · rw [LinearMap.mem_ker, hw]
    exact hv0

/-- Stronger variant. Suppose that for every `B ∈ E` with `1 - B ≠ 0` there is a
nonzero vector `v ∈ range (1 - B)` fixed by some `A ∈ E`, where `A` may depend on `v`
and `B`. Then `1 ∈ E`. -/
theorem one_mem_of_local_on_images (E : Submodule K (Module.End K U))
    (hm : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E)
    (h : ∀ B ∈ E, (1 : Module.End K U) - B ≠ 0 →
      ∃ v ∈ LinearMap.range ((1 : Module.End K U) - B), v ≠ 0 ∧ ∃ A ∈ E, A v = v) :
    (1 : Module.End K U) ∈ E := by
  have key : ∀ n : ℕ, ∀ B ∈ E,
      Module.finrank K U - Module.finrank K (LinearMap.ker ((1 : Module.End K U) - B)) ≤ n →
      (1 : Module.End K U) ∈ E := by
    intro n
    induction n with
    | zero =>
      intro B hB hle
      by_cases h0 : (1 : Module.End K U) - B = 0
      · have hB1 : B = 1 := (sub_eq_zero.mp h0).symm
        rw [← hB1]
        exact hB
      · obtain ⟨v, hv, hv0, A, hA, hAv⟩ := h B hB h0
        obtain ⟨_, hlt⟩ := step E hm hA hB hv hv0 hAv
        have := Submodule.finrank_le (LinearMap.ker (1 - (A + B - A * B)))
        omega
    | succ n ih =>
      intro B hB hle
      by_cases h0 : (1 : Module.End K U) - B = 0
      · have hB1 : B = 1 := (sub_eq_zero.mp h0).symm
        rw [← hB1]
        exact hB
      · obtain ⟨v, hv, hv0, A, hA, hAv⟩ := h B hB h0
        obtain ⟨hmem, hlt⟩ := step E hm hA hB hv hv0 hAv
        have := Submodule.finrank_le (LinearMap.ker (1 - (A + B - A * B)))
        exact ih _ hmem (by omega)
  exact key (Module.finrank K U) 0 E.zero_mem (Nat.sub_le _ _)

/-- Main identity (2). For a composition-closed subspace `E` of `End_K(U)`,
`1 ∈ E` iff every vector is fixed by some element of `E`. -/
theorem one_mem_iff_local (E : Submodule K (Module.End K U))
    (hm : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E) :
    (1 : Module.End K U) ∈ E ↔ ∀ v : U, ∃ A ∈ E, A v = v := by
  constructor
  · intro h1 v
    exact ⟨1, h1, rfl⟩
  · intro h
    apply one_mem_of_local_on_images E hm
    intro B _ h0
    obtain ⟨u, hu⟩ : ∃ u, ((1 : Module.End K U) - B) u ≠ 0 := by
      by_contra hc
      apply h0
      ext u
      by_contra hu
      exact hc ⟨u, hu⟩
    obtain ⟨A, hA, hAv⟩ := h (((1 : Module.End K U) - B) u)
    exact ⟨((1 : Module.End K U) - B) u, LinearMap.mem_range_self _ _, hu, A, hA, hAv⟩

-- Scope: full local-to-global identity, 1 ∈ E ↔ ∀ v, ∃ A ∈ E, A v = v.
#print axioms PairLocal.one_mem_iff_local
-- Scope: stronger variant, one fixed nonzero vector in each nonzero range(1 - B) suffices.
#print axioms PairLocal.one_mem_of_local_on_images

end PairLocal
