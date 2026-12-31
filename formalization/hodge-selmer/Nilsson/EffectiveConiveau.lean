module

public import Nilsson.EffectiveMinimum
public import Nilsson.EffectiveDetection
public import Nilsson.EffectiveSharp
public import Nilsson.EffectiveEmbedding

/-!
# Comparing the two effectivity tests on a simple constituent

Both the spectral calculation and the tensor-diagram threshold enter
these implications. The integer r can have either sign.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

variable {I H : Type*} [Fintype I] [AddGroup H] [Fintype H]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- At fixed weight w, all Hodge exponents are bounded by w−2r. -/
def HodgeBound (π : ℝ → V →ₗ[K] V) (w r : ℤ) : Prop :=
  ∀ t ∈ spectrum π, t + 2*r ≤ w

namespace Signs

variable (S : Signs I H) (U : Constituent (elliptic I)) (π : ℝ → V →ₗ[K] V)

theorem hodge_bound
    (eval : Submodule.span K (S.images U.γ U.d π) = ⊤)
    (maps : ∀ g, Nonempty (Extremes π U.d (S.exponentZ U.γ g))) (r : ℤ) :
    HodgeBound π U.w r ↔ U.d + S.level (fun i => (U.γ i:ℝ)) + 2*r ≤ U.w := by
  have he := S.exact_level U.γ U.d π eval maps
  exact ⟨fun h => h _ he.1,fun h _ ht => (add_le_add_left (he.2 ht) _).trans h⟩

theorem fields
    (h : S.Independent)
    (eval : Submodule.span K (S.images U.γ U.d π) = ⊤)
    (maps : ∀ g, Nonempty (Extremes π U.d (S.exponentZ U.γ g))) (r : ℤ) :
    U.occurs r ↔ HodgeBound π U.w r := by
  rw [U.criterion,S.hodge_bound U π eval maps,S.unrestricted h,
    ← mass_cast,elliptic_length,le_sub_iff_add_le]
  exact_mod_cast Iff.rfl

/-- The witness character is explicit and independent of the
geometric realization of the orbit. Every simple constituent with
this character, weight and derived degree has the same gap. -/
theorem dependent
    (h : ¬ S.Independent) (c : H) (hc : ∀ i, S.ε i c = -1) (m : ℕ) :
    ∃ (v : I → ℤ) (w : ℕ), length (elliptic I) v = w ∧
      ∀ U : Constituent (elliptic I), U.γ = v → U.d = 0 → U.w = w →
      ∀ π : ℝ → V →ₗ[K] V, Submodule.span K (S.images U.γ U.d π) = ⊤ →
      (∀ g, Nonempty (Extremes π U.d (S.exponentZ U.γ g))) →
      ∀ r : ℤ, (HodgeBound π U.w r ↔ r ≤ (m:ℤ)) ∧ (U.occurs r ↔ r ≤ 0) := by
  obtain ⟨v,w,hl,hh,ht⟩ := S.discrepancy h c hc m
  refine ⟨v,w,hl,fun U hv hd hw π eval maps r => ?_⟩
  constructor
  · rw [S.hodge_bound U π eval maps,hd,hv,hw,Nat.cast_zero,zero_add]
    simpa using hh r
  · rw [U.criterion,hv,hd,hw,Nat.cast_zero,zero_add,le_sub_iff_add_le]
    exact ht r

end Signs
end Nilsson.Effective

#print axioms Nilsson.Effective.Signs.fields
#print axioms Nilsson.Effective.Signs.dependent
