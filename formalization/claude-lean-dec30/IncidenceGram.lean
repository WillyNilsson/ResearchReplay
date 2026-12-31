import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# IncidenceGram

The finite-dimensional linear algebra behind the Gram criterion in the proof of
Proposition `coho`.

Setting:
* `U`, `V`, `W` are vector spaces over a field `K`.
* `V` is finite-dimensional only where this is needed.
* `s : U → V` is linear.
* `q` is a bilinear form on `V`. It is left-nondegenerate:
  `∀ x, (∀ y, q x y = 0) → x = 0`.

The Gram pairing pulled back along `s` is `gram s q u u' = q (s u) (s u')`. Its radical
is the left radical, which is the kernel of `gram s q : U → Dual U`. Its rank is the
`finrank` of the range of that map.
-/

namespace IncidenceGram

open Module

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The pulled-back Gram pairing `(u, u') ↦ q (s u) (s u')`. It is the map
`U → Dual U` given by `s^∨ ∘ q ∘ s`. -/
def gram (s : U →ₗ[K] V) (q : V →ₗ[K] V →ₗ[K] K) : U →ₗ[K] U →ₗ[K] K :=
  (s.dualMap ∘ₗ (q : V →ₗ[K] Module.Dual K V)) ∘ₗ s

theorem gram_apply (s : U →ₗ[K] V) (q : V →ₗ[K] V →ₗ[K] K) (u u' : U) :
    gram s q u u' = q (s u) (s u') := rfl

/-- Radical of the pulled-back Gram pairing is `ker s`. This needs `s` surjective and
`q` left-nondegenerate. -/
theorem ker_gram (s : U →ₗ[K] V) (q : V →ₗ[K] V →ₗ[K] K)
    (hs : Function.Surjective s) (hq : ∀ x, (∀ y, q x y = 0) → x = 0) :
    LinearMap.ker (gram s q) = LinearMap.ker s := by
  ext u
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    apply hq
    intro y
    obtain ⟨u', rfl⟩ := hs y
    have := LinearMap.congr_fun h u'
    rw [gram_apply] at this
    simpa using this
  · intro h
    ext u'
    rw [gram_apply, h, map_zero]
    simp

theorem comp_injective (s : U →ₗ[K] V) (q : V →ₗ[K] V →ₗ[K] K)
    (hs : Function.Surjective s) (hq : ∀ x, (∀ y, q x y = 0) → x = 0) :
    Function.Injective (s.dualMap ∘ₗ (q : V →ₗ[K] Module.Dual K V)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply hq
  intro y
  obtain ⟨u, rfl⟩ := hs y
  have := LinearMap.congr_fun hx u
  simpa [LinearMap.dualMap_apply] using this

theorem range_gram (s : U →ₗ[K] V) (q : V →ₗ[K] V →ₗ[K] K) :
    LinearMap.range (gram s q)
      = (LinearMap.range s).map (s.dualMap ∘ₗ (q : V →ₗ[K] Module.Dual K V)) := by
  unfold gram
  exact LinearMap.range_comp _ _

/-- Rank of the pulled-back Gram pairing equals `dim V`. This needs `s` surjective and
`q` left-nondegenerate. -/
theorem finrank_range_gram (s : U →ₗ[K] V) (q : V →ₗ[K] V →ₗ[K] K)
    (hs : Function.Surjective s) (hq : ∀ x, (∀ y, q x y = 0) → x = 0) :
    finrank K (LinearMap.range (gram s q)) = finrank K V := by
  rw [range_gram, LinearMap.range_eq_top.mpr hs, Submodule.map_top]
  exact (LinearEquiv.ofInjective _ (comp_injective s q hs hq)).finrank_eq.symm

/-- Converse. Let `V` be finite-dimensional. If the rank of the pulled-back Gram pairing
equals `dim V`, then `s` is onto. No surjectivity or nondegeneracy is assumed here. -/
theorem surjective_of_finrank_gram [FiniteDimensional K V]
    (s : U →ₗ[K] V) (q : V →ₗ[K] V →ₗ[K] K)
    (h : finrank K (LinearMap.range (gram s q)) = finrank K V) :
    Function.Surjective s := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h1 : finrank K (LinearMap.range (gram s q)) ≤ finrank K (LinearMap.range s) := by
    rw [range_gram]
    exact Submodule.finrank_map_le _ _
  have h2 : finrank K (LinearMap.range s) ≤ finrank K V := Submodule.finrank_le _
  omega

/-- Factorization. Let `s : U → V` and `d : U → W` be surjective with `ker d = ker s`.
Then there is a unique linear equivalence `i : W ≃ V` with `s = i ∘ d`. -/
theorem exists_unique_factor (s : U →ₗ[K] V) (d : U →ₗ[K] W)
    (hs : Function.Surjective s) (hd : Function.Surjective d)
    (hker : LinearMap.ker d = LinearMap.ker s) :
    ∃! i : W ≃ₗ[K] V, ∀ u, s u = i (d u) := by
  let e₁ := d.quotKerEquivOfSurjective hd
  let e₂ := Submodule.quotEquivOfEq _ _ hker
  let e₃ := s.quotKerEquivOfSurjective hs
  let i : W ≃ₗ[K] V := e₁.symm.trans (e₂.trans e₃)
  have hfac : ∀ u, s u = i (d u) := by
    intro u
    have h1 : e₁.symm (d u) = Submodule.Quotient.mk u := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show s u = e₃ (e₂ (e₁.symm (d u)))
    rw [h1]
    rfl
  refine ⟨i, hfac, ?_⟩
  intro j hj
  ext w
  obtain ⟨u, rfl⟩ := hd w
  rw [← hj u, ← hfac u]

/-- Combined statement. Assume `q` is left-nondegenerate and `V` is finite-dimensional.
If `s` is surjective, the radical of the Gram pairing is `ker s` and its rank is
`dim V`. Separately, rank equal to `dim V` forces `s` onto. -/
theorem gram_criterion [FiniteDimensional K V]
    (s : U →ₗ[K] V) (q : V →ₗ[K] V →ₗ[K] K)
    (hq : ∀ x, (∀ y, q x y = 0) → x = 0) :
    (Function.Surjective s →
        LinearMap.ker (gram s q) = LinearMap.ker s ∧
        finrank K (LinearMap.range (gram s q)) = finrank K V) ∧
    (finrank K (LinearMap.range (gram s q)) = finrank K V → Function.Surjective s) :=
  ⟨fun hs => ⟨ker_gram s q hs hq, finrank_range_gram s q hs hq⟩,
   surjective_of_finrank_gram s q⟩

end IncidenceGram

#print axioms IncidenceGram.ker_gram
#print axioms IncidenceGram.finrank_range_gram
#print axioms IncidenceGram.surjective_of_finrank_gram
#print axioms IncidenceGram.exists_unique_factor
#print axioms IncidenceGram.gram_criterion
