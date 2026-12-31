import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# RankSplit

This is the linear-algebra core of the splitting step in the manuscript: the retraction
`((q A₀ i)⁻¹ q)|_C`, stated over an arbitrary field. The maps `i : E → X` and
`q : Y → E` are arbitrary linear maps, not literal inclusions or projections.
The factorization of `A` through the column bundle is `j ∘ f`.
-/

namespace RankSplit

open Module

variable {K : Type*} [Field K]
variable {E X Y U : Type*}
variable [AddCommGroup E] [Module K E] [AddCommGroup X] [Module K X]
variable [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]

/-- Any retraction `ρ` of `g` splits `U` as `range g ⊕ ker ρ`. -/
theorem isCompl_of_retraction (g : E →ₗ[K] U) (ρ : U →ₗ[K] E)
    (h : ∀ x, ρ (g x) = x) :
    IsCompl (LinearMap.range g) (LinearMap.ker ρ) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    have hy : ρ (g y) = 0 := LinearMap.mem_ker.mp hx'
    rw [h] at hy
    rw [hy, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro u _
    rw [Submodule.mem_sup]
    refine ⟨g (ρ u), LinearMap.mem_range_self g (ρ u), u - g (ρ u), ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, h, sub_self]
    · rw [add_comm, sub_add_cancel]

/-- Dimension count for any retraction. -/
theorem finrank_eq_of_retraction [FiniteDimensional K U] (g : E →ₗ[K] U)
    (ρ : U →ₗ[K] E) (h : ∀ x, ρ (g x) = x) :
    finrank K U = finrank K E + finrank K (LinearMap.ker ρ) := by
  have hs : Function.Surjective ρ := fun e => ⟨g e, h e⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker ρ
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h1
  omega

/-- Converse: every complement of the image of an injective `g` is the kernel of some
retraction. -/
theorem exists_retraction_of_isCompl (g : E →ₗ[K] U) (hg : Function.Injective g)
    (W : Submodule K U) (hc : IsCompl (LinearMap.range g) W) :
    ∃ ρ : U →ₗ[K] E, (∀ x, ρ (g x) = x) ∧ LinearMap.ker ρ = W := by
  refine ⟨((LinearEquiv.ofInjective g hg).symm : LinearMap.range g →ₗ[K] E) ∘ₗ
    Submodule.projectionOnto _ _ hc, ?_, ?_⟩
  · intro x
    have h1 : Submodule.projectionOnto _ _ hc (g x) =
        LinearEquiv.ofInjective g hg x := by
      have h2 : g x = ((LinearEquiv.ofInjective g hg x : LinearMap.range g) : U) :=
        (LinearEquiv.ofInjective_apply g x).symm
      rw [h2, Submodule.projectionOnto_apply_left]
    show (LinearEquiv.ofInjective g hg).symm
      (Submodule.projectionOnto _ _ hc (g x)) = x
    rw [h1, LinearEquiv.symm_apply_apply]
  · ext u
    rw [LinearMap.mem_ker]
    show (LinearEquiv.ofInjective g hg).symm
      (Submodule.projectionOnto _ _ hc u) = 0 ↔ u ∈ W
    rw [LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker,
      Submodule.ker_projectionOnto]

/-- The explicit retraction `(q j f i)⁻¹ ∘ q ∘ j`. -/
noncomputable def residualRetraction (i : E →ₗ[K] X) (q : Y →ₗ[K] E)
    (f : X →ₗ[K] U) (j : U →ₗ[K] Y)
    (h : Function.Bijective (q ∘ₗ j ∘ₗ f ∘ₗ i)) : U →ₗ[K] E :=
  ((LinearEquiv.ofBijective _ h).symm : E →ₗ[K] E) ∘ₗ q ∘ₗ j

theorem residualRetraction_spec (i : E →ₗ[K] X) (q : Y →ₗ[K] E)
    (f : X →ₗ[K] U) (j : U →ₗ[K] Y)
    (h : Function.Bijective (q ∘ₗ j ∘ₗ f ∘ₗ i)) (x : E) :
    residualRetraction i q f j h (f (i x)) = x := by
  show (LinearEquiv.ofBijective _ h).symm ((LinearEquiv.ofBijective _ h) x) = x
  exact LinearEquiv.symm_apply_apply _ x

/- Scope: over any field, for finite-dimensional `E, X, Y, U` and arbitrary linear maps
`i, q, f, j` with `q ∘ j ∘ f ∘ i` bijective, the explicit map `ρ = (q j f i)⁻¹ q j` is a
retraction of `f ∘ i`. Moreover `U = range (f ∘ i) ⊕ ker ρ`,
`finrank U = finrank E + finrank (ker ρ)`, and
`finrank E ≤ finrank (range (j ∘ f)) ≤ finrank U`. No injectivity of `j` is assumed.
The converse statements are `isCompl_of_retraction`, `finrank_eq_of_retraction` and
`exists_retraction_of_isCompl`. -/
theorem residual_split [FiniteDimensional K U] [FiniteDimensional K Y]
    (i : E →ₗ[K] X) (q : Y →ₗ[K] E) (f : X →ₗ[K] U) (j : U →ₗ[K] Y)
    (h : Function.Bijective (q ∘ₗ j ∘ₗ f ∘ₗ i)) :
    (∀ x, residualRetraction i q f j h ((f ∘ₗ i) x) = x) ∧
    IsCompl (LinearMap.range (f ∘ₗ i)) (LinearMap.ker (residualRetraction i q f j h)) ∧
    finrank K U = finrank K E + finrank K (LinearMap.ker (residualRetraction i q f j h)) ∧
    finrank K E ≤ finrank K (LinearMap.range (j ∘ₗ f)) ∧
    finrank K (LinearMap.range (j ∘ₗ f)) ≤ finrank K U := by
  have hr : ∀ x, residualRetraction i q f j h ((f ∘ₗ i) x) = x :=
    fun x => residualRetraction_spec i q f j h x
  have hinj : Function.Injective ((j ∘ₗ f) ∘ₗ i) := by
    intro a b hab
    apply h.1
    show q (j (f (i a))) = q (j (f (i b)))
    have hab' : j (f (i a)) = j (f (i b)) := hab
    rw [hab']
  refine ⟨hr, isCompl_of_retraction _ _ hr, finrank_eq_of_retraction _ _ hr, ?_, ?_⟩
  · rw [← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range i (j ∘ₗ f))
  · exact (Submodule.finrank_mono (LinearMap.range_comp_le_range f j)).trans
      (LinearMap.finrank_range_le j)

end RankSplit

#print axioms RankSplit.residual_split
#print axioms RankSplit.isCompl_of_retraction
#print axioms RankSplit.finrank_eq_of_retraction
#print axioms RankSplit.exists_retraction_of_isCompl
