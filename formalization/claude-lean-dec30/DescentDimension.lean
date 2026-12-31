import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# DescentDimension

This file formalizes the abstract linear algebra behind the bound on the number of
missing classes (Section "A bound on the number of missing classes").

* `finrank_add_le`: if `C', M ≤ W` and a linear map `f : W → V` is injective on
  `C' ⊓ M` and sends `C' ⊓ M` into `C ≤ V`, then `dim C' + dim M ≤ dim C + dim W`.
* `mapQ_injective`: for `g : B → C'` and `C0 ≤ C'` with `I = g⁻¹ C0`, the induced map
  `B/I → C'/C0` is injective.
* `defect_bound`: with additionally `dim C ≤ dim C0`,
  `dim B + dim M ≤ dim I + dim W`, i.e. `dim B − dim I ≤ dim W − dim M`.
-/

namespace DescentDimension

open Module

variable {K : Type*} [Field K]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {B : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]

/-- Intersection dimension argument. -/
theorem finrank_add_le (C' M : Submodule K W) (C : Submodule K V) (f : W →ₗ[K] V)
    (hinj : Set.InjOn f (C' ⊓ M : Submodule K W))
    (hmap : ∀ x ∈ C' ⊓ M, f x ∈ C) :
    finrank K C' + finrank K M ≤ finrank K C + finrank K W := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C' M
  have h2 := Submodule.finrank_le (C' ⊔ M)
  have h3 : finrank K (C' ⊓ M : Submodule K W) ≤ finrank K C := by
    let φ : (C' ⊓ M : Submodule K W) →ₗ[K] C :=
      LinearMap.codRestrict C (f.comp (C' ⊓ M).subtype) (fun x => hmap x.1 x.2)
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
    intro x y hxy
    have hfx : f x = f y := congrArg Subtype.val hxy
    exact Subtype.ext (hinj x.2 y.2 hfx)
  omega

/-- The quotient injection `B / g⁻¹(C0) ↪ C' / C0`. -/
theorem mapQ_injective {C' : Type*} [AddCommGroup C'] [Module K C']
    (g : B →ₗ[K] C') (C0 : Submodule K C') :
    Function.Injective ((C0.comap g).mapQ C0 g le_rfl) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply,
    Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hx

/-- Defect bound: `dim B − dim I ≤ dim W − dim M` (stated additively), where
`I = g⁻¹(C0)` for `g : B → C'`, `C0 ≤ C'`, `dim C ≤ dim C0`. -/
theorem defect_bound (C' M : Submodule K W) (C : Submodule K V) (f : W →ₗ[K] V)
    (hinj : Set.InjOn f (C' ⊓ M : Submodule K W))
    (hmap : ∀ x ∈ C' ⊓ M, f x ∈ C)
    (g : B →ₗ[K] C') (C0 : Submodule K C') (hC : finrank K C ≤ finrank K C0) :
    finrank K B + finrank K M ≤ finrank K (C0.comap g) + finrank K W := by
  have hq := LinearMap.finrank_le_finrank_of_injective (mapQ_injective g C0)
  have e1 := Submodule.finrank_quotient_add_finrank (C0.comap g)
  have e2 := Submodule.finrank_quotient_add_finrank C0
  have h := finrank_add_le C' M C f hinj hmap
  omega

/-- Subtractive form of the defect bound. -/
theorem defect_bound_sub (C' M : Submodule K W) (C : Submodule K V) (f : W →ₗ[K] V)
    (hinj : Set.InjOn f (C' ⊓ M : Submodule K W))
    (hmap : ∀ x ∈ C' ⊓ M, f x ∈ C)
    (g : B →ₗ[K] C') (C0 : Submodule K C') (hC : finrank K C ≤ finrank K C0) :
    finrank K B - finrank K (C0.comap g) ≤ finrank K W - finrank K M := by
  have h := defect_bound C' M C f hinj hmap g C0 hC
  have hM := Submodule.finrank_le M
  omega

#print axioms DescentDimension.finrank_add_le
#print axioms DescentDimension.mapQ_injective
#print axioms DescentDimension.defect_bound
#print axioms DescentDimension.defect_bound_sub

end DescentDimension
