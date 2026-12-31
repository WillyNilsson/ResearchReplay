-- Requires Mathlib.LinearAlgebra.Dimension.RankNullity, which was listed among the additional locally available imports.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith

namespace SerreColength

open Module

/-
Scope: linear-algebra codimension bound from the proof in serre.tex, where the
subspace U is stated to have codimension at most kM.

Reading of the hypothesis: the excerpt's phrase "f_i and P of rank ≤ k" is taken
to mean that only P has rank ≤ k, i.e. finrank (range P) ≤ k.
No rank condition on the f_i is used.

Statement: E, V, W are finite dimensional over a field K, f_i : E → V for
i : Fin M, and P : V → W. Let U = ⋂_i ker (P ∘ f_i). Then
dim E ≤ dim U + k * M.

The case M = 0 is included: then U = E and the bound is trivial.

Proof: the map E → (Fin M → range P), x ↦ (P (f_i x))_i, has kernel U.
Its range has dimension at most M * dim (range P). Apply rank-nullity.
-/
theorem codim_iInf_ker_le {K E V W : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    [FiniteDimensional K E] [FiniteDimensional K V] [FiniteDimensional K W]
    (M k : ℕ) (f : Fin M → (E →ₗ[K] V)) (P : V →ₗ[K] W)
    (hP : finrank K (LinearMap.range P) ≤ k) :
    finrank K E ≤ finrank K (↥(⨅ i, LinearMap.ker (P ∘ₗ f i))) + k * M := by
  -- the map to `Fin M → range P`
  let Φ : E →ₗ[K] (Fin M → LinearMap.range P) :=
    LinearMap.pi (fun i => (P ∘ₗ f i).codRestrict (LinearMap.range P)
      (fun x => LinearMap.mem_range_self P (f i x)))
  have hker : LinearMap.ker Φ = ⨅ i, LinearMap.ker (P ∘ₗ f i) := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, Φ, LinearMap.pi_apply,
      funext_iff, Pi.zero_apply]
    constructor
    · intro h i
      have := congrArg Subtype.val (h i)
      simpa using this
    · intro h i
      apply Subtype.ext
      simpa using h i
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker] at h1
  have h2 : finrank K (LinearMap.range Φ) ≤ finrank K (Fin M → LinearMap.range P) :=
    Submodule.finrank_le _
  have h3 : finrank K (Fin M → LinearMap.range P) = M * finrank K (LinearMap.range P) := by
    rw [Module.finrank_pi_fintype]
    simp
  have h4 : M * finrank K (LinearMap.range P) ≤ k * M := by
    rw [mul_comm]
    exact Nat.mul_le_mul hP le_rfl
  omega

end SerreColength

#print axioms SerreColength.codim_iInf_ker_le
