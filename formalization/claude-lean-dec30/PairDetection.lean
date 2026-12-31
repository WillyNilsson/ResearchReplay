import PairSeparation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# PairDetection

Abstract correspondence pair criterion (Section 2 of the manuscript).

Setting: `K` a field, `D`, `U` finite-dimensional, `P : D ≃ₗ[K] U` (the hard Lefschetz
isomorphism). `R ⊆ Hom(U, D)` is a subspace closed under `S₁ ∘ P ∘ S₂`. It plays the
role of the coefficient span of correspondences of shift `-k`. A family
`φ : I → Dual K U` is surjective; this is the Poincaré duality realization of all forms.

We build `E = P ∘ R ⊆ End(U)`, show that it is closed under composition and that
`1 ∈ E ↔ P⁻¹ ∈ R`, and then apply `PairSeparation.one_mem_iff_dual`.
Rational descent is not treated here; it is a separate step.
-/

namespace PairDetection

variable {K D U I : Type*} [Field K] [AddCommGroup D] [Module K D]
  [AddCommGroup U] [Module K U] [FiniteDimensional K D] [FiniteDimensional K U]

/-- Left composition with `P`, as a linear map `Hom(U,D) → End(U)`. -/
def pushP (P : D ≃ₗ[K] U) : (U →ₗ[K] D) →ₗ[K] Module.End K U where
  toFun S := P.toLinearMap ∘ₗ S
  map_add' S T := by ext u; simp
  map_smul' c S := by ext u; simp

/-- The product-closed image `E = P ∘ R`. -/
def imageE (P : D ≃ₗ[K] U) (R : Submodule K (U →ₗ[K] D)) :
    Submodule K (Module.End K U) :=
  R.map (pushP P)

theorem mem_imageE (P : D ≃ₗ[K] U) (R : Submodule K (U →ₗ[K] D))
    (A : Module.End K U) :
    A ∈ imageE P R ↔ ∃ S ∈ R, P.toLinearMap ∘ₗ S = A := by
  rw [imageE, Submodule.mem_map]
  rfl

theorem imageE_mul (P : D ≃ₗ[K] U) (R : Submodule K (U →ₗ[K] D))
    (hR : ∀ S₁ ∈ R, ∀ S₂ ∈ R, S₁ ∘ₗ P.toLinearMap ∘ₗ S₂ ∈ R) :
    ∀ A ∈ imageE P R, ∀ B ∈ imageE P R, A * B ∈ imageE P R := by
  intro A hA B hB
  obtain ⟨S₁, h1, rfl⟩ := (mem_imageE P R A).mp hA
  obtain ⟨S₂, h2, rfl⟩ := (mem_imageE P R B).mp hB
  exact (mem_imageE P R _).mpr ⟨_, hR S₁ h1 S₂ h2, LinearMap.ext fun u => rfl⟩

theorem one_mem_imageE_iff (P : D ≃ₗ[K] U) (R : Submodule K (U →ₗ[K] D)) :
    (1 : Module.End K U) ∈ imageE P R ↔ P.symm.toLinearMap ∈ R := by
  constructor
  · intro h
    obtain ⟨S, hS, hPS⟩ := (mem_imageE P R 1).mp h
    have hSeq : S = P.symm.toLinearMap := by
      apply LinearMap.ext
      intro u
      have h' : P (S u) = u := LinearMap.congr_fun hPS u
      show S u = P.symm u
      calc S u = P.symm (P (S u)) := (P.symm_apply_apply _).symm
        _ = P.symm u := by rw [h']
    rw [← hSeq]
    exact hS
  · intro h
    exact (mem_imageE P R 1).mpr ⟨_, h, LinearMap.ext fun u => P.apply_symm_apply u⟩

-- Scope: full abstract pair criterion. P⁻¹ ∈ R iff every pair (x, y) with
-- φ_y(Px) ≠ 0 admits some S ∈ R with φ_y(P S P x) ≠ 0.
theorem symm_mem_iff (P : D ≃ₗ[K] U) (R : Submodule K (U →ₗ[K] D))
    (hR : ∀ S₁ ∈ R, ∀ S₂ ∈ R, S₁ ∘ₗ P.toLinearMap ∘ₗ S₂ ∈ R)
    (φ : I → Module.Dual K U) (hφ : Function.Surjective φ) :
    P.symm.toLinearMap ∈ R ↔
      ∀ x : D, ∀ y : I, φ y (P x) ≠ 0 → ∃ S ∈ R, φ y (P (S (P x))) ≠ 0 := by
  rw [← one_mem_imageE_iff P R,
    PairSeparation.one_mem_iff_dual _ (imageE_mul P R hR)]
  constructor
  · intro h x y hxy
    obtain ⟨A, hA, hA0⟩ := h (P x) (φ y) hxy
    obtain ⟨S, hS, rfl⟩ := (mem_imageE P R A).mp hA
    exact ⟨S, hS, hA0⟩
  · intro h v ψ hv
    obtain ⟨y, rfl⟩ := hφ ψ
    obtain ⟨S, hS, hS0⟩ := h (P.symm v) y (by rwa [P.apply_symm_apply])
    refine ⟨P.toLinearMap ∘ₗ S, (mem_imageE P R _).mpr ⟨S, hS, rfl⟩, ?_⟩
    rw [P.apply_symm_apply] at hS0
    exact hS0

-- Scope: strengthened criterion for R = span K t. The witness S may be taken from t.
theorem symm_mem_iff_span (P : D ≃ₗ[K] U) (R : Submodule K (U →ₗ[K] D))
    (t : Set (U →ₗ[K] D)) (hspan : R = Submodule.span K t)
    (hR : ∀ S₁ ∈ R, ∀ S₂ ∈ R, S₁ ∘ₗ P.toLinearMap ∘ₗ S₂ ∈ R)
    (φ : I → Module.Dual K U) (hφ : Function.Surjective φ) :
    P.symm.toLinearMap ∈ R ↔
      ∀ x : D, ∀ y : I, φ y (P x) ≠ 0 → ∃ S ∈ t, φ y (P (S (P x))) ≠ 0 := by
  rw [symm_mem_iff P R hR φ hφ]
  constructor
  · intro h x y hxy
    obtain ⟨S, hS, hS0⟩ := h x y hxy
    by_contra hc
    let f : (U →ₗ[K] D) →ₗ[K] K :=
      (φ y) ∘ₗ ((PairSeparation.evalAt (P x)) ∘ₗ pushP P)
    have hc' : ∀ S' ∈ t, f S' = 0 := by
      intro S' hS'
      by_contra hne
      exact hc ⟨S', hS', hne⟩
    have hle : Submodule.span K t ≤ LinearMap.ker f :=
      Submodule.span_le.mpr (fun S' hS' => LinearMap.mem_ker.mpr (hc' S' hS'))
    have hSspan : S ∈ Submodule.span K t := by rw [← hspan]; exact hS
    have h0 : f S = 0 := LinearMap.mem_ker.mp (hle hSspan)
    exact hS0 h0
  · intro h x y hxy
    obtain ⟨S, hS, hS0⟩ := h x y hxy
    exact ⟨S, by rw [hspan]; exact Submodule.subset_span hS, hS0⟩

#print axioms PairDetection.symm_mem_iff
#print axioms PairDetection.symm_mem_iff_span

end PairDetection
