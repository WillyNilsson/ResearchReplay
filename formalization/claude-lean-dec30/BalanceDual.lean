import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# BalanceDual

This is the linear-algebra core of the duality step `d_j(W^⊥) = d_j(W)` in the
manuscript. It is stated with genuine algebraic duals and no geometric setup.

* `V` is a finite dimensional vector space over a field `K`.
* `D ≤ V` and `U ≤ Module.Dual K V` are subspaces.
* `Dᗮ := D.dualAnnihilator` is the subspace of `Module.Dual K V` of functionals
  vanishing on `D`.
* `Uᗮ := U.dualCoannihilator` is the subspace of `V` of vectors killed by every
  functional in `U`.

We prove the following.
1. The deficit equality `dim Dᗮ - dim Uᗮ = dim U - dim D` in `ℤ`.
2. Annihilators reverse inclusions.
3. Stability under an endomorphism passes to stability under its adjoint
   (`dualMap`), in both directions.
4. Double annihilation returns the original subspace.
-/

namespace BalanceDual

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section Deficit

variable [FiniteDimensional K V]

/-- The dimension formula for the annihilator of a subspace of `V`. -/
theorem finrank_dualAnnihilator_add (D : Submodule K V) :
    finrank K D + finrank K D.dualAnnihilator = finrank K V :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq D

/-- The dimension formula for the coannihilator of a subspace of `V*`. -/
theorem finrank_dualCoannihilator_add (U : Submodule K (Module.Dual K V)) :
    finrank K U + finrank K U.dualCoannihilator = finrank K V :=
  Subspace.finrank_add_finrank_dualCoannihilator_eq U

-- Scope: equality of deficits of dual subspaces, as integers:
-- dim Dᗮ - dim Uᗮ = dim U - dim D, for D ≤ V and U ≤ V* with V finite dimensional.
theorem deficit_eq (D : Submodule K V) (U : Submodule K (Module.Dual K V)) :
    (finrank K D.dualAnnihilator : ℤ) - (finrank K U.dualCoannihilator : ℤ)
      = (finrank K U : ℤ) - (finrank K D : ℤ) := by
  have h1 := finrank_dualAnnihilator_add D
  have h2 := finrank_dualCoannihilator_add U
  omega

end Deficit

section Order

/-- The annihilator reverses inclusions of subspaces of `V`. -/
theorem dualAnnihilator_antitone {D₁ D₂ : Submodule K V} (h : D₁ ≤ D₂) :
    D₂.dualAnnihilator ≤ D₁.dualAnnihilator :=
  Submodule.dualAnnihilator_anti h

/-- The coannihilator reverses inclusions of subspaces of `V*`. -/
theorem dualCoannihilator_antitone {U₁ U₂ : Submodule K (Module.Dual K V)}
    (h : U₁ ≤ U₂) : U₂.dualCoannihilator ≤ U₁.dualCoannihilator :=
  Submodule.dualCoannihilator_anti h

end Order

section Stability

/-- If `D` is stable under `f`, then `Dᗮ` is stable under the adjoint `f.dualMap`. -/
theorem dualAnnihilator_stable (f : V →ₗ[K] V) (D : Submodule K V)
    (hD : ∀ v ∈ D, f v ∈ D) :
    ∀ φ ∈ D.dualAnnihilator, f.dualMap φ ∈ D.dualAnnihilator := by
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ ⊢
  intro w hw
  rw [LinearMap.dualMap_apply]
  exact hφ _ (hD w hw)

/-- If `U ≤ V*` is stable under the adjoint `f.dualMap`, then `Uᗮ` is stable under `f`. -/
theorem dualCoannihilator_stable (f : V →ₗ[K] V) (U : Submodule K (Module.Dual K V))
    (hU : ∀ φ ∈ U, f.dualMap φ ∈ U) :
    ∀ v ∈ U.dualCoannihilator, f v ∈ U.dualCoannihilator := by
  intro v hv
  rw [Submodule.mem_dualCoannihilator] at hv ⊢
  intro φ hφ
  have h := hv _ (hU φ hφ)
  rwa [LinearMap.dualMap_apply] at h

end Stability

section Double

/-- Double annihilation for subspaces of `V`; finite dimensionality is not needed. -/
theorem double_annihilator (D : Submodule K V) :
    D.dualAnnihilator.dualCoannihilator = D :=
  Subspace.dualAnnihilator_dualCoannihilator_eq

/-- Double annihilation for subspaces of `V*`, with `V` finite dimensional. -/
theorem double_coannihilator [FiniteDimensional K V] (U : Submodule K (Module.Dual K V)) :
    U.dualCoannihilator.dualAnnihilator = U :=
  Subspace.dualCoannihilator_dualAnnihilator_eq

end Double

-- Scope: bundled statement. It combines the deficit equality, the two double
-- annihilation identities, and the transfer of stability under an
-- endomorphism `f` and its adjoint, for D ≤ V and U ≤ V* with V finite dimensional.
theorem balance_dual [FiniteDimensional K V] (D : Submodule K V)
    (U : Submodule K (Module.Dual K V)) (f : V →ₗ[K] V) :
    ((finrank K D.dualAnnihilator : ℤ) - (finrank K U.dualCoannihilator : ℤ)
        = (finrank K U : ℤ) - (finrank K D : ℤ)) ∧
    D.dualAnnihilator.dualCoannihilator = D ∧
    U.dualCoannihilator.dualAnnihilator = U ∧
    ((∀ v ∈ D, f v ∈ D) → ∀ φ ∈ D.dualAnnihilator, f.dualMap φ ∈ D.dualAnnihilator) ∧
    ((∀ φ ∈ U, f.dualMap φ ∈ U) → ∀ v ∈ U.dualCoannihilator, f v ∈ U.dualCoannihilator) :=
  ⟨deficit_eq D U, double_annihilator D, double_coannihilator U,
    dualAnnihilator_stable f D, dualCoannihilator_stable f U⟩

end BalanceDual

#print axioms BalanceDual.deficit_eq
#print axioms BalanceDual.dualAnnihilator_antitone
#print axioms BalanceDual.dualCoannihilator_antitone
#print axioms BalanceDual.dualAnnihilator_stable
#print axioms BalanceDual.dualCoannihilator_stable
#print axioms BalanceDual.double_annihilator
#print axioms BalanceDual.double_coannihilator
#print axioms BalanceDual.balance_dual
