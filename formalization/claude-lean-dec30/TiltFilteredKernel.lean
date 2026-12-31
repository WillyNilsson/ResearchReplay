import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Linarith

/-!
Kernel of the map induced on a graded layer (tilt.tex, around lines 393–397).

Setting: `P : U →ₗ[K] V` is injective. We have `N ≤ M` in `U` and `T ≤ R` in `V`,
with `P(M) ≤ R` and `P(N) ≤ T`.

* `indMap` is the induced map `M/N → R/T`.
* `ker_indMap` identifies its kernel with the image of `M ∩ P⁻¹T` in `M/N`.
* `embMap` sends `(M ∩ P⁻¹T)/N` to `T/P(N)`, and `embMap_injective` shows it is injective.
* `main` gives `dim(M ∩ P⁻¹T) − dim N ≤ dim T − dim N` together with `dim N = dim P(N)`.
-/

namespace TiltFilteredKernel

open Module

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

/-- The restriction `M → R` of `P`. -/
def resMap (P : U →ₗ[K] V) (M : Submodule K U) (R : Submodule K V)
    (hMR : M.map P ≤ R) : M →ₗ[K] R :=
  LinearMap.codRestrict R (P.comp M.subtype)
    (fun x => show P (x : U) ∈ R from hMR (Submodule.mem_map_of_mem x.2))

/-- The induced map `M/N → R/T`. -/
def indMap (P : U →ₗ[K] V) (M N : Submodule K U) (R T : Submodule K V)
    (hMR : M.map P ≤ R) (hNT : N.map P ≤ T) :
    (M ⧸ N.comap M.subtype) →ₗ[K] (R ⧸ T.comap R.subtype) :=
  Submodule.mapQ (N.comap M.subtype) (T.comap R.subtype) (resMap P M R hMR) (by
    intro x hx
    show P (x : U) ∈ T
    exact hNT (Submodule.mem_map_of_mem (f := P) (show (x : U) ∈ N from hx)))

theorem indMap_mk_eq_zero_iff (P : U →ₗ[K] V) (M N : Submodule K U) (R T : Submodule K V)
    (hMR : M.map P ≤ R) (hNT : N.map P ≤ T) (x : M) :
    indMap P M N R T hMR hNT (Submodule.Quotient.mk x) = 0 ↔ P (x : U) ∈ T := by
  unfold indMap
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

/-- Exact kernel identification: `ker(M/N → R/T)` is the image of `M ∩ P⁻¹T`. -/
theorem ker_indMap (P : U →ₗ[K] V) (M N : Submodule K U) (R T : Submodule K V)
    (hMR : M.map P ≤ R) (hNT : N.map P ≤ T) :
    LinearMap.ker (indMap P M N R T hMR hNT) =
      ((T.comap P).comap M.subtype).map (N.comap M.subtype).mkQ := by
  ext q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  simp only [LinearMap.mem_ker, Submodule.mkQ_apply]
  rw [indMap_mk_eq_zero_iff, Submodule.mem_map]
  constructor
  · intro h
    exact ⟨x, h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    simp only [Submodule.mkQ_apply] at hyx
    rw [Submodule.Quotient.eq] at hyx
    have h1 : P (y : U) ∈ T := hy
    have h2 : ((y : U) - x) ∈ N := by simpa [Submodule.mem_comap] using hyx
    have h3 : P ((y : U) - x) ∈ T := hNT (Submodule.mem_map_of_mem h2)
    rw [map_sub] at h3
    have h4 := T.sub_mem h1 h3
    simpa using h4

/-- The map `(M ∩ P⁻¹T)/N → T/P(N)`. -/
def embMap (P : U →ₗ[K] V) (M N : Submodule K U) (T : Submodule K V) :
    ((M ⊓ T.comap P : Submodule K U) ⧸ N.comap (M ⊓ T.comap P : Submodule K U).subtype) →ₗ[K]
      (T ⧸ (N.map P).comap T.subtype) :=
  Submodule.mapQ _ _ (resMap P (M ⊓ T.comap P : Submodule K U) T (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact Submodule.mem_comap.mp (Submodule.mem_inf.mp hx).2))
    (by
      intro x hx
      show P (x : U) ∈ N.map P
      exact Submodule.mem_map_of_mem (show (x : U) ∈ N from hx))

theorem embMap_injective (P : U →ₗ[K] V) (hP : Function.Injective P)
    (M N : Submodule K U) (T : Submodule K V) :
    Function.Injective (embMap P M N T) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [Submodule.mkQ_apply] at hq ⊢
  unfold embMap at hq
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.Quotient.mk_eq_zero]
  have h1 : P (x : U) ∈ N.map P := hq
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp h1
  have hyx' : y = (x : U) := hP hyx
  show (x : U) ∈ N
  rw [← hyx']
  exact hy

/-- Finrank form of the embedding: `dim((M ∩ P⁻¹T)/N) ≤ dim(T/P(N))`. -/
theorem finrank_quot_le [FiniteDimensional K V] (P : U →ₗ[K] V) (hP : Function.Injective P)
    (M N : Submodule K U) (T : Submodule K V) :
    finrank K ((M ⊓ T.comap P : Submodule K U) ⧸
        N.comap (M ⊓ T.comap P : Submodule K U).subtype) ≤
      finrank K (T ⧸ (N.map P).comap T.subtype) :=
  LinearMap.finrank_le_finrank_of_injective (embMap_injective P hP M N T)

/- Scope: the explicit injection `P|_{M ∩ P⁻¹T} : M ∩ P⁻¹T → T` gives
   `dim(M ∩ P⁻¹T) − dim N ≤ dim T − dim N` over ℤ. We also show `N ≤ M ∩ P⁻¹T`,
   so the left side is a genuine dimension of a quotient, and `dim N = dim P(N)`. -/
theorem main [FiniteDimensional K U] [FiniteDimensional K V]
    (P : U →ₗ[K] V) (hP : Function.Injective P)
    (M N : Submodule K U) (R T : Submodule K V)
    (hNM : N ≤ M) (_hTR : T ≤ R) (_hMR : M.map P ≤ R) (hNT : N.map P ≤ T) :
    N ≤ (M ⊓ T.comap P : Submodule K U) ∧ finrank K N = finrank K (N.map P) ∧
      ((finrank K (M ⊓ T.comap P : Submodule K U) : ℤ) - finrank K N ≤
        (finrank K T : ℤ) - finrank K N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact Submodule.mem_inf.mpr
      ⟨hNM hx, Submodule.mem_comap.mpr (hNT (Submodule.mem_map_of_mem hx))⟩
  · exact (Submodule.equivMapOfInjective P hP N).finrank_eq
  · have hmap : (M ⊓ T.comap P : Submodule K U).map P ≤ T := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact Submodule.mem_comap.mp (Submodule.mem_inf.mp hx).2
    have hinj : Function.Injective (resMap P (M ⊓ T.comap P : Submodule K U) T hmap) := by
      intro a b hab
      have h : P (a : U) = P (b : U) := congrArg Subtype.val hab
      exact Subtype.ext (hP h)
    have hle : finrank K (M ⊓ T.comap P : Submodule K U) ≤ finrank K T :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have hle' : (finrank K (M ⊓ T.comap P : Submodule K U) : ℤ) ≤ (finrank K T : ℤ) := by
      exact_mod_cast hle
    linarith

end TiltFilteredKernel

#print axioms TiltFilteredKernel.ker_indMap
#print axioms TiltFilteredKernel.embMap_injective
#print axioms TiltFilteredKernel.finrank_quot_le
#print axioms TiltFilteredKernel.main
