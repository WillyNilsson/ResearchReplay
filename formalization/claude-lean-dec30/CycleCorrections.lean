import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# CycleCorrections

Linear-algebra components of the inductive correction step in Section 5c of the manuscript:

* `isotropic_lift`: if `r + T u` is isotropic for every `u`, then `r ⟂ range T` and
  `range T` is totally isotropic (characteristic ≠ 2, symmetric bilinear form).
* `correction_iff_projection`: given a linear map `π` whose kernel on the orthogonal space
  of `range T` is exactly `range T` (the "projection to N^⊥/N"), a correction `u` with
  `r + T u = 0` exists iff `π r = 0`.
* `average_correction`: finite-group averaging produces an invariant correction.

No claim about higher lifts or the deformation-theoretic input (Sections 6–10) is made;
the bilinear form, `T` (playing the role of `(q,k) ↦ μ(q) + hk + kh`) and the group action
are abstract hypotheses.
-/

namespace CycleCorrections

open scoped BigOperators

section Bilinear

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

-- Scope: symmetric bilinear form `B` over a field with `2 ≠ 0`; isotropy of every
-- `r + T u` forces `r ⟂ range T` and `range T` totally isotropic.
theorem isotropic_lift (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ x y, B x y = B y x)
    (h2 : (2 : K) ≠ 0) (T : U →ₗ[K] V) (r : V)
    (hiso : ∀ u, B (r + T u) (r + T u) = 0) :
    (∀ u, B r (T u) = 0) ∧ (∀ u v, B (T u) (T v) = 0) := by
  have expand : ∀ x y : V, B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
    intro x y
    simp only [map_add, LinearMap.add_apply]
    linear_combination hB y x
  have h0 : B r r = 0 := by
    have := hiso 0
    simpa using this
  have hTT : ∀ u, B (T u) (T u) = 0 := by
    intro u
    have h1 := hiso u
    have h2' : B (r + T (-u)) (r + T (-u)) = 0 := hiso (-u)
    rw [expand] at h1 h2'
    simp only [map_neg, LinearMap.neg_apply, neg_neg, mul_neg] at h2'
    have : (2 : K) * B (T u) (T u) = 0 := by
      linear_combination h1 + h2' - 2 * h0
    exact (mul_eq_zero.mp this).resolve_left h2
  refine ⟨?_, ?_⟩
  · intro u
    have h1 := hiso u
    rw [expand] at h1
    have : (2 : K) * B r (T u) = 0 := by
      linear_combination h1 - h0 - hTT u
    exact (mul_eq_zero.mp this).resolve_left h2
  · intro u v
    have h3 := hTT (u + v)
    have e : B (T (u + v)) (T (u + v))
        = B (T u) (T u) + 2 * B (T u) (T v) + B (T v) (T v) := by
      rw [map_add]; exact expand _ _
    have : (2 : K) * B (T u) (T v) = 0 := by
      linear_combination h3 - e - hTT u - hTT v
    exact (mul_eq_zero.mp this).resolve_left h2

-- Scope: reduction of the correction equation `r + T u = 0` to vanishing of a projection
-- `π` whose kernel, restricted to the orthogonal space of `range T`, equals `range T`.
theorem correction_iff_projection (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ x y, B x y = B y x)
    (h2 : (2 : K) ≠ 0) (T : U →ₗ[K] V) {Q : Type*} [AddCommGroup Q] [Module K Q]
    (π : V →ₗ[K] Q)
    (hker : ∀ x, (∀ u, B x (T u) = 0) → (π x = 0 ↔ x ∈ LinearMap.range T))
    (r : V) (hiso : ∀ u, B (r + T u) (r + T u) = 0) :
    (∃ u, r + T u = 0) ↔ π r = 0 := by
  obtain ⟨hr, _⟩ := isotropic_lift B hB h2 T r hiso
  constructor
  · rintro ⟨u, hu⟩
    rw [hker r hr, LinearMap.mem_range]
    exact ⟨-u, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hu).symm⟩
  · intro h
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp ((hker r hr).mp h)
    exact ⟨-u, by rw [map_neg]; simp [hu]⟩

end Bilinear

-- Scope: finite group `G` acting additively and `F`-linearly (F = averaging field) on
-- `U`, `V`; `T` intertwines, target `r` fixed, `|G|` invertible in `F`. A solution of
-- `T u = r` can be replaced by a `G`-invariant one.
theorem average_correction {F G U V : Type*} [Field F] [Group G] [Fintype G]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [DistribMulAction G U] [DistribMulAction G V]
    [SMulCommClass G F U] [SMulCommClass G F V]
    (T : U →ₗ[F] V) (hT : ∀ (g : G) (u : U), T (g • u) = g • T u)
    (r : V) (hr : ∀ g : G, g • r = r) (hcard : (Fintype.card G : F) ≠ 0)
    (hsol : ∃ u, T u = r) :
    ∃ u : U, (∀ g : G, g • u = u) ∧ T u = r := by
  obtain ⟨u, hu⟩ := hsol
  refine ⟨(Fintype.card G : F)⁻¹ • ∑ g : G, g • u, ?_, ?_⟩
  · intro h
    rw [smul_comm h ((Fintype.card G : F)⁻¹), Finset.smul_sum]
    congr 1
    simp only [smul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => g • u)
  · rw [map_smul, map_sum]
    simp only [hT, hu, hr]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (R := F),
      smul_smul, inv_mul_cancel₀ hcard, one_smul]

end CycleCorrections

#print axioms CycleCorrections.isotropic_lift
#print axioms CycleCorrections.correction_iff_projection
#print axioms CycleCorrections.average_correction
