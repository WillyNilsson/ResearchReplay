import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SexticGoodPrime: self-duality of the projected lattice

Setting: `K` is a field and `R : Subring K`. `V` is a `K`-vector space.
`B` is a symmetric `K`-bilinear form on `V`.
The lattice `Λ` is an additive subgroup of `V` that is closed under multiplication
by elements of `R`. This makes it an `R`-submodule. It spans `V` over `K`.

The dual is `Λᵛ = {x | ∀ y ∈ Λ, B x y ∈ R}`.

`P` is a `K`-linear idempotent. It is self-adjoint for `B` and preserves `Λ`.

We prove the following.
* `P Λ = Λ ∩ range P`.
* The orthogonal splitting `x = P x + (x - P x)` inside `Λ`.
  This splitting is unique, and `range P ⟂ ker P`.
* If `Λ = Λᵛ`, then `P Λ` is self-dual inside `range P`.
  We test both against `P Λ` and against `P y` for `y ∈ Λ`.

The spanning hypothesis and the symmetry of `B` are part of the setting.
They are not needed for these particular algebraic statements.
-/

namespace SexticGoodPrime

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The dual of `Λ` with respect to `B`, defined by `R`-integrality. -/
def dual (R : Subring K) (B : LinearMap.BilinForm K V) (Λ : Set V) : Set V :=
  {x | ∀ y ∈ Λ, B x y ∈ R}

/-- `P Λ = Λ ∩ range P` for an idempotent `P` preserving `Λ`. -/
theorem image_eq_inter_range (P : V →ₗ[K] V) (hP : ∀ x, P (P x) = P x)
    (Λ : AddSubgroup V) (hPΛ : ∀ x ∈ Λ, P x ∈ Λ) :
    P '' (Λ : Set V) = (Λ : Set V) ∩ Set.range P := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hPΛ x hx, x, rfl⟩
  · rintro ⟨hy, z, rfl⟩
    exact ⟨P z, hy, hP z⟩

/-- The image `P Λ` is again closed under `R`-scalars, so it is an `R`-submodule. -/
theorem image_smul_mem (R : Subring K) (P : V →ₗ[K] V) (Λ : AddSubgroup V)
    (hRΛ : ∀ r ∈ R, ∀ x ∈ Λ, r • x ∈ Λ) (r : K) (hr : r ∈ R) (y : V)
    (hy : y ∈ P '' (Λ : Set V)) : r • y ∈ P '' (Λ : Set V) := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨r • x, hRΛ r hr x hx, map_smul P r x⟩

/-- Orthogonality of `range P` and `ker P` for a self-adjoint idempotent. -/
theorem range_orth_ker (B : LinearMap.BilinForm K V) (P : V →ₗ[K] V)
    (hadj : ∀ x y, B (P x) y = B x (P y))
    (a b : V) (ha : a ∈ Set.range P) (hb : P b = 0) : B a b = 0 := by
  obtain ⟨z, rfl⟩ := ha
  rw [hadj, hb, map_zero]

/-- The orthogonality `B (P u) (v - P v) = 0` used for the splitting. -/
theorem proj_orth (B : LinearMap.BilinForm K V) (P : V →ₗ[K] V)
    (hP : ∀ x, P (P x) = P x) (hadj : ∀ x y, B (P x) y = B x (P y)) (u v : V) :
    B (P u) (v - P v) = 0 := by
  rw [hadj, map_sub, hP, sub_self, map_zero]

/-- Orthogonal splitting of `Λ`.
Every `x ∈ Λ` is `P x + (x - P x)`.
Here `P x ∈ Λ ∩ range P` and `x - P x ∈ Λ ∩ ker P`.
This decomposition along `range P ⊕ ker P` is unique. -/
theorem splitting (P : V →ₗ[K] V) (hP : ∀ x, P (P x) = P x)
    (Λ : AddSubgroup V) (hPΛ : ∀ x ∈ Λ, P x ∈ Λ) (x : V) (hx : x ∈ Λ) :
    (P x ∈ Λ ∧ P x ∈ Set.range P) ∧ (x - P x ∈ Λ ∧ P (x - P x) = 0) ∧
      x = P x + (x - P x) ∧
      (∀ a b : V, a ∈ Set.range P → P b = 0 → x = a + b → a = P x) := by
  refine ⟨⟨hPΛ x hx, x, rfl⟩, ⟨Λ.sub_mem hx (hPΛ x hx), ?_⟩, ?_, ?_⟩
  · rw [map_sub, hP, sub_self]
  · abel
  · intro a b ha hb h
    obtain ⟨z, rfl⟩ := ha
    rw [h, map_add, hP, hb, add_zero]

/-- Self-duality of `P Λ` inside `range P`, tested against `P Λ`.
This assumes `Λ = Λᵛ`. -/
theorem selfDual_image (R : Subring K) (B : LinearMap.BilinForm K V)
    (_hBsymm : ∀ x y, B x y = B y x)
    (P : V →ₗ[K] V) (hP : ∀ x, P (P x) = P x)
    (hadj : ∀ x y, B (P x) y = B x (P y))
    (Λ : AddSubgroup V) (_hRΛ : ∀ r ∈ R, ∀ x ∈ Λ, r • x ∈ Λ)
    (_hspan : Submodule.span K (Λ : Set V) = ⊤)
    (hPΛ : ∀ x ∈ Λ, P x ∈ Λ)
    (hself : dual R B (Λ : Set V) = (Λ : Set V)) :
    {x | x ∈ Set.range P ∧ ∀ y ∈ P '' (Λ : Set V), B x y ∈ R} = P '' (Λ : Set V) := by
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, h⟩
    have hmem : P z ∈ dual R B (Λ : Set V) := by
      intro y hy
      have := h (P y) ⟨y, hy, rfl⟩
      rwa [← hadj, hP] at this
    rw [hself] at hmem
    exact ⟨P z, hmem, hP z⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, rfl⟩, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    have hz' : P z ∈ dual R B (Λ : Set V) := by
      rw [hself]
      exact hPΛ z hz
    exact (show ∀ y ∈ (Λ : Set V), B (P z) y ∈ R from hz') (P w) (hPΛ w hw)

/-- Self-duality of `P Λ` inside `range P`, tested against `P y` for `y ∈ Λ`.
This assumes `Λ = Λᵛ`. -/
theorem selfDual_test_P (R : Subring K) (B : LinearMap.BilinForm K V)
    (P : V →ₗ[K] V) (hP : ∀ x, P (P x) = P x)
    (hadj : ∀ x y, B (P x) y = B x (P y))
    (Λ : AddSubgroup V) (hPΛ : ∀ x ∈ Λ, P x ∈ Λ)
    (hself : dual R B (Λ : Set V) = (Λ : Set V)) :
    {x | x ∈ Set.range P ∧ ∀ y ∈ (Λ : Set V), B x (P y) ∈ R} = P '' (Λ : Set V) := by
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, h⟩
    have hmem : P z ∈ dual R B (Λ : Set V) := by
      intro y hy
      have := h y hy
      rwa [← hadj, hP] at this
    rw [hself] at hmem
    exact ⟨P z, hmem, hP z⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, rfl⟩, ?_⟩
    intro w hw
    have hz' : P z ∈ dual R B (Λ : Set V) := by
      rw [hself]
      exact hPΛ z hz
    exact (show ∀ y ∈ (Λ : Set V), B (P z) y ∈ R from hz') (P w) (hPΛ w hw)

end SexticGoodPrime

-- Scope: P Λ = Λ ∩ range P.
#print axioms SexticGoodPrime.image_eq_inter_range
-- Scope: orthogonal splitting of Λ, with uniqueness.
#print axioms SexticGoodPrime.splitting
-- Scope: range P is orthogonal to ker P.
#print axioms SexticGoodPrime.range_orth_ker
-- Scope: self-duality of P Λ inside range P, tested against P Λ.
#print axioms SexticGoodPrime.selfDual_image
-- Scope: self-duality of P Λ inside range P, tested against P y.
#print axioms SexticGoodPrime.selfDual_test_P
