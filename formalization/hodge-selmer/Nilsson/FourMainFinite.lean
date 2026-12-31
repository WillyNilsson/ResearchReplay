module

public import Nilsson.FourMainTheorem

/-! # A single finite list for all powers -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open scoped TensorProduct

variable {k J : Type*} [Field k]
  {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  [∀ j, FiniteDimensional k (V j)]

/-- Use only rational vectors from the indicated input spaces.
Defects take values in any vector spaces, allowing stabilizer
points with larger-field coefficients. -/
theorem finite_inputs (U : ∀ j, Submodule k (V j)) :
    ∃ s : ∀ j, Finset (V j), (∀ j, (s j : Set (V j)) ⊆ U j) ∧
      (∀ j, (s j).card = Module.finrank k (U j)) ∧
      (∀ j, Submodule.span k (s j : Set (V j)) = U j) := by
  choose s hs hc he _ using fun j =>
    Submodule.exists_finset_span_eq_linearIndepOn k (U j : Set (V j))
  exact ⟨s,hs,fun j => (hc j).trans (congrArg (fun U : Submodule k (V j) =>
    Module.finrank k U) (Submodule.span_eq (U j))),fun j => (he j).trans (Submodule.span_eq _)⟩

universe u

variable {G K I R L : Type*} [Group G] [Field K] [Group L]
  {T : Column.{_,_,u} G K} {C : CM G K I} {A : R → Ideal T}
  {B : R → Set (Column.{_,_,u} G K)} {q : G →* L}
  [Fintype R] [Fintype I] [Nonempty I] [IsAlgClosed K]

/-- Joint finite-list statement of Theorem main. Γ denotes ambient
transformations, and d their linear defects on the input spaces.
The rational family indexed by Z may comprise all tensor powers,
without a finiteness hypothesis on Z. -/
theorem all_powers [Fintype J] [Algebra k K]
    (D : Reduction C C.H A B) (O : Original C B q) (H : Subgroup L)
    (hq : ∀ h ∈ C.H, q h ∈ H)
    (U : ∀ j, Submodule k (V j))
    {Γ : Type*} (π : Γ → L)
    {W : J → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module k (W j)]
    (d : ∀ j, Γ → V j →ₗ[k] W j)
    (cover : ∀ γ, (∀ j, ∀ v ∈ U j, d j γ v = 0) → ∃ g, q g = π γ)
    {Z : Type*} (M : Z → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
    (ρ : ∀ a, L →* (K ⊗[k] M a) ≃ₗ[K] (K ⊗[k] M a))
    (target : ∀ a, Submodule k (M a))
    (generated : (∀ j, Finset (V j)) → ∀ a, Submodule k (M a))
    (hodge : ∀ a, ∀ h ∈ H, ∀ t ∈ (target a).baseChange K, ρ a h t = t)
    (duality : ∀ s : ∀ j, Finset (V j), (∀ j, (s j : Set (V j)) ⊆ U j) →
      (∀ j, Submodule.span k (s j : Set (V j)) = U j) →
      ∀ a t, (∀ γ, (∀ j, ∀ v ∈ s j, d j γ v = 0) → ρ a (π γ) t = t) →
        t ∈ (generated s a).baseChange K) :
    ∃ s : ∀ j, Finset (V j), (∀ j, (s j : Set (V j)) ⊆ U j) ∧
      (∑ j, (s j).card) = ∑ j, Module.finrank k (U j) ∧ ∀ a, target a ≤ generated s a := by
  obtain ⟨s,hs,hc,he⟩ := finite_inputs U
  refine ⟨s,hs,by simp [hc],?_⟩
  intro a
  apply FourSharp.Standard.descend_submodule K
  intro t ht
  apply duality s hs he
  intro γ h
  have hs' (j) : U j ≤ LinearMap.ker (d j γ) := by
    rw [← he j]
    exact Submodule.span_le.mpr (h j)
  obtain ⟨g,hg⟩ := cover γ (fun j _ hv => hs' j hv)
  rw [← hg]
  exact hodge a _ (O.restrict D H hq g) t ht

end Nilsson.FourMain

#print axioms Nilsson.FourMain.finite_inputs
#print axioms Nilsson.FourMain.all_powers
