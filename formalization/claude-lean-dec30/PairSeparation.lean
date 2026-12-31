import PairLocal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# PairSeparation

Dual form of the local-to-global criterion (2), under the exact hypotheses of
`PairLocal`: `K` is a field, `U` is finite-dimensional over `K`, and
`E ⊆ End_K(U)` is a subspace closed under composition.

* `one_mem_iff_dual`:
  `1 ∈ E` iff for every `v` and every linear form `φ` with `φ v ≠ 0`
  there is `A ∈ E` with `φ (A v) ≠ 0`.
* `exists_normalized_witness`:
  if `1 ∉ E`, then there are `v` and `φ` with `φ v = 1` and
  `φ (A v) = 0` for all `A ∈ E`.

The image space `E v` is built as `E.map (evalAt v)`. Separation goes through
the quotient `U ⧸ E v` and `Module.Projective.exists_dual_eq_one`.
-/

namespace PairSeparation

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- Evaluation at `v`, as a linear map `End_K(U) → U`. -/
def evalAt (v : U) : Module.End K U →ₗ[K] U where
  toFun A := A v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The image space `E v = {A v | A ∈ E}`, a subspace of `U`. -/
def imageSpace (E : Submodule K (Module.End K U)) (v : U) : Submodule K U :=
  E.map (evalAt v)

theorem mem_imageSpace (E : Submodule K (Module.End K U)) (v w : U) :
    w ∈ imageSpace E v ↔ ∃ A ∈ E, A v = w := by
  rw [imageSpace, Submodule.mem_map]
  rfl

/-- Separation of a vector from a subspace by a normalized linear form. -/
theorem exists_dual_sep {W : Submodule K U} {x : U} (hx : x ∉ W) :
    ∃ φ : Module.Dual K U, φ x = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  have hq : W.mkQ x ≠ 0 := by
    intro h
    exact hx ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hq
  refine ⟨f.comp W.mkQ, hf, fun w hw => ?_⟩
  have h0 : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
  rw [LinearMap.comp_apply, h0, map_zero]

/-- Normalized witness: if `1 ∉ E`, some `v` and `φ` satisfy `φ v = 1` and
`φ (A v) = 0` for every `A ∈ E`. -/
theorem exists_normalized_witness (E : Submodule K (Module.End K U))
    (hm : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E) (h1 : (1 : Module.End K U) ∉ E) :
    ∃ v : U, ∃ φ : Module.Dual K U, φ v = 1 ∧ ∀ A ∈ E, φ (A v) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : U, ∀ A ∈ E, A v ≠ v := by
    by_contra hc
    apply h1
    apply (PairLocal.one_mem_iff_local E hm).mpr
    intro v
    by_contra hv
    exact hc ⟨v, fun A hA hAv => hv ⟨A, hA, hAv⟩⟩
  have hvW : v ∉ imageSpace E v := by
    rw [mem_imageSpace]
    rintro ⟨A, hA, hAv⟩
    exact hv A hA hAv
  obtain ⟨φ, hφ1, hφ0⟩ := exists_dual_sep hvW
  exact ⟨v, φ, hφ1, fun A hA => hφ0 _ ((mem_imageSpace E v (A v)).mpr ⟨A, hA, rfl⟩)⟩

/-- Dual statement of (2): `1 ∈ E` iff every pair `(v, φ)` with `φ v ≠ 0`
admits some `A ∈ E` with `φ (A v) ≠ 0`. -/
theorem one_mem_iff_dual (E : Submodule K (Module.End K U))
    (hm : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E) :
    (1 : Module.End K U) ∈ E ↔
      ∀ v : U, ∀ φ : Module.Dual K U, φ v ≠ 0 → ∃ A ∈ E, φ (A v) ≠ 0 := by
  constructor
  · intro h1 v φ hφ
    exact ⟨1, h1, hφ⟩
  · intro h
    by_contra h1
    obtain ⟨v, φ, hφ1, hφ0⟩ := exists_normalized_witness E hm h1
    obtain ⟨A, hA, hAv⟩ := h v φ (by rw [hφ1]; exact one_ne_zero)
    exact hAv (hφ0 A hA)

/-- Failure of (2) is equivalent to the existence of a normalized
separating pair `(v, φ)`. -/
theorem not_one_mem_iff_witness (E : Submodule K (Module.End K U))
    (hm : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E) :
    (1 : Module.End K U) ∉ E ↔
      ∃ v : U, ∃ φ : Module.Dual K U, φ v = 1 ∧ ∀ A ∈ E, φ (A v) = 0 := by
  constructor
  · exact exists_normalized_witness E hm
  · rintro ⟨v, φ, hφ1, hφ0⟩ h1
    have := hφ0 1 h1
    rw [show (1 : Module.End K U) v = v from rfl, hφ1] at this
    exact one_ne_zero this

-- Scope: dual form of (2), 1 ∈ E ↔ ∀ v φ, φ v ≠ 0 → ∃ A ∈ E, φ (A v) ≠ 0.
#print axioms PairSeparation.one_mem_iff_dual
-- Scope: normalized witness φ v = 1 and φ (E v) = 0 whenever 1 ∉ E.
#print axioms PairSeparation.exists_normalized_witness
-- Scope: 1 ∉ E is equivalent to the existence of a normalized witness.
#print axioms PairSeparation.not_one_mem_iff_witness

end PairSeparation
