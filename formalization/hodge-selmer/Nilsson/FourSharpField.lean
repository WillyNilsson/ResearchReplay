module

public import Nilsson.FourSharpExact
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Necessity of exact field/rank cofinality for standard inputs

Use a normal label field E and test just one unbalanced place.
Rational conjugacy transports every nonzero marked weight to that
place. The argument includes d=4, when the center alone is insufficient.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Standard

open Finset

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    {E F : IntermediateField k Ω}

/-- Stabilizing an embedded normal field pointwise is independent
of the embedding. The common ambient Galois extension may be infinite. -/
theorem field_le [Normal k E] [Normal k F] (σ : E →ₐ[k] Ω) (τ : F →ₐ[k] Ω)
    (h : ∀ g : Ω ≃ₐ[k] Ω, (∀ x, g (τ x) = τ x) → ∀ y, g (σ y) = σ y) : E ≤ F := by
  conv_rhs => rw [← InfiniteGalois.fixedField_fixingSubgroup F]
  apply (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
  intro g hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro y hy
  rw [← AlgHom.fieldRange_of_normal σ] at hy
  obtain ⟨z,rfl⟩ := hy
  apply h g _ z
  intro x
  apply hg
  exact (AlgHom.fieldRange_of_normal τ).le (show τ x ∈ τ.fieldRange from ⟨x,rfl⟩)

variable {K V I J : Type*} [Field K] [Fintype V] {d : ℕ}

def Ordinary (L : Labels V d) (w : V → I → ℤ)
    {U : Type} [Fintype U] (T : Tensor K V U) : Prop :=
  L.tested K 4 U T ∧
  ∀ x, T x ≠ 0 → ∀ i, ∃ y, T y ≠ 0 ∧ |weight L.total y| = |weight w x i|

omit [Fintype V] in
theorem ordinary_fixed (L : Labels V d) (w : V → I → ℤ)
    (hd : 4 ≤ d) (sig : |∑ j, L.sig j| = (d:ℤ)-2)
    {U : Type} [Fintype U] {T : Tensor K V U} (h : Ordinary L w T) :
    Supported w ⊥ T := by
  intro x hx
  change weight w x = 0
  funext i
  obtain ⟨y,hy,he⟩ := h.2 x hx i
  have hn : weight L.total y = 0 := by
    by_contra hn
    have hh := L.length (by omega) (h.1.2 y hy) hn
    have hb := h.1.1
    omega
  rw [hn,abs_zero,eq_comm,abs_eq_zero] at he
  exact he

/-- The basis blocks of the standard eigenspaces are labelled
equivariantly. A block with a marked label is a single standard
module or dual, hence has a basis bijective to Fin d. -/
structure Blocks (w : V → I → ℤ) (F : J → IntermediateField k Ω)
    (E : IntermediateField k Ω) (s : J → ℕ) (d : ℕ) where
  label : ∀ j, (F j →ₐ[k] Ω) → Option (E →ₐ[k] Ω)
  slot : ∀ j, (F j →ₐ[k] Ω) → V → Prop
  equivariant : ∀ j τ σ, label j τ = some σ → ∀ g : Ω ≃ₐ[k] Ω,
    label j (g.toAlgHom.comp τ) = some (g.toAlgHom.comp σ)
  inactive : ∀ j τ, label j τ = none → ∀ v, slot j τ v → w v = 0
  dimension : ∀ j τ σ, label j τ = some σ → Nonempty (Fin (s j) ≃ Fin d)

def Inputs (K : Type*) [Field K] (L : Labels V d) {w : V → I → ℤ}
    {F : J → IntermediateField k Ω} {s : J → ℕ} (C : Blocks w F E s d)
    (U : Type) [Fintype U] (T : Tensor K V U) : Prop :=
  Ordinary L w T ∨ (∀ x, T x ≠ 0 → ∃ j τ, ∀ i, C.slot j τ (x i) ∨ w (x i) = 0)

theorem necessary (L : Labels V d) (w : V → I → ℤ)
    (hd : 4 ≤ d) (sig : |∑ j, L.sig j| = (d:ℤ)-2)
    (F : J → IntermediateField k Ω) [∀ j, Normal k (F j)] [Normal k E]
    (s : J → ℕ) (C : Blocks w F E s d) {P D : V → V → K} (hp : Neutral w P) (hq : Neutral w D)
    {U : Type} [Fintype U] {T : Tensor K V U}
    (h : Generated (Inputs K L C) P D T)
    {x : U → V} (hx : T x ≠ 0) (hn : weight w x ≠ 0) :
    ∃ j, s j = d ∧ E ≤ F j := by
  by_contra hnone
  have hs : Supported w ⊥ T := by
    apply h.support hp hq
    intro W _ A ha
    rcases ha with ho|hd'
    · exact ordinary_fixed L w hd sig ho
    intro y hy
    change weight w y = 0
    by_contra hw
    obtain ⟨j,τ,he⟩ := hd' y hy
    cases ht : C.label j τ with
    | none =>
      apply hw
      exact sum_eq_zero fun i _ => (he i).elim (C.inactive j τ ht _) id
    | some σ =>
      obtain ⟨e⟩ := C.dimension j τ σ ht
      apply hnone
      refine ⟨j,by simpa using Fintype.card_congr e,field_le σ τ ?_⟩
      intro g hg z
      have hh := C.equivariant j τ σ ht g
      have hτ : g.toAlgHom.comp τ = τ := AlgHom.ext hg
      rw [hτ,ht,Option.some.injEq] at hh
      exact DFunLike.congr_fun hh.symm z
  exact hn (hs _ hx)

end Nilsson.FourSharp.Standard

#print axioms Nilsson.FourSharp.Standard.field_le
#print axioms Nilsson.FourSharp.Standard.ordinary_fixed
#print axioms Nilsson.FourSharp.Standard.necessary
