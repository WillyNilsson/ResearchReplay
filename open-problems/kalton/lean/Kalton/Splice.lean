import Kalton.Bands

/-!
# Refinement of a family of projections

The projections in an intermediate resolution may have ranges of
arbitrary density. Finite-dimensional systems on their ranges combine
to give a system on the whole space.
-/
noncomputable section
open Set

namespace Kalton

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Splitting (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type u
  p : I → E →L[ℝ] E
  proj : ∀ i x, p i (p i x) = p i x
  orth : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0
  total : ∀ (x : E) (g : StrongDual ℝ E), (∀ i, g (p i x) = 0) → g x = 0

namespace Splitting

variable (R : Splitting E)

theorem closed (i : R.I) : IsClosed (imL (R.p i) : Set E) := by
  have he : (imL (R.p i) : Set E) = {x | R.p i x = x} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact R.proj _ _
    · intro hx
      exact ⟨x,hx⟩
  rw [he]
  exact isClosed_eq (R.p i).continuous continuous_id

theorem on_image (i : R.I) (x : imL (R.p i)) : (R.p i).rangeRestrict x.val = x := by
  apply Subtype.ext
  obtain ⟨z,hz⟩ := x.property
  change R.p i z = x.val at hz
  change R.p i x.val = x.val
  rw [← hz, R.proj]

theorem off_image (i j : R.I) (h : i ≠ j) (x : imL (R.p j)) :
    (R.p i).rangeRestrict x.val = 0 := by
  apply Subtype.ext
  obtain ⟨z,hz⟩ := x.property
  change R.p j z = x.val at hz
  change R.p i x.val = 0
  rw [← hz, R.orth i j h]

variable (B : ∀ i, Bands (imL (R.p i)))

def block (i : R.I) (k : (B i).I) : E →L[ℝ] E :=
  (imL (R.p i)).subtypeL.comp (((B i).p k).comp (R.p i).rangeRestrict)

theorem block_eval (i : R.I) (k : (B i).I) (x : E) :
    R.block B i k x = ((B i).p k ((R.p i).rangeRestrict x)).val := rfl

theorem small (i : R.I) (k : (B i).I) : FiniteDimensional ℝ (imL (R.block B i k)) := by
  letI := (B i).small k
  apply Submodule.finiteDimensional_of_le
    (S₂ := Submodule.map (imL (R.p i)).subtype (imL ((B i).p k)))
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨(R.p i).rangeRestrict x,rfl⟩,rfl⟩

include B in
theorem refine : Nonempty (Bands E) := by
  refine ⟨⟨Σ i : R.I, (B i).I,fun a ↦ R.block B a.1 a.2,fun a ↦ R.small B a.1 a.2,?_,?_,?_⟩⟩
  · rintro ⟨i,k⟩ x
    simp only [block_eval, on_image, Bands.proj]
  · rintro ⟨i,k⟩ ⟨j,l⟩ h x
    by_cases hij : i = j
    · subst j
      have hk : k ≠ l := fun e ↦ h (by rw [e])
      simp only [block_eval,on_image,(B i).orth k l hk]
      rfl
    · simp only [block_eval,off_image _ _ _ hij,map_zero]
      rfl
  · intro x g h
    apply R.total x g
    intro i
    apply (B i).strong ((R.p i).rangeRestrict x) (g.comp (imL (R.p i)).subtypeL)
    intro k
    rcases h ⟨i,k⟩ with hk | hk
    · exact Or.inl (Subtype.ext hk)
    · right
      intro y
      have he := hk y.val
      rw [block_eval, on_image] at he
      exact he

end Splitting
end Kalton
