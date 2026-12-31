module

public import Nilsson.RealRealize
public import Nilsson.RealModel

/-!
# Transferring identities to the compact models
-/

@[expose] public section
noncomputable section
namespace Nilsson.Compact

open RealBounds

variable {K I T ι : Type*} [Field K] [CharZero K] {G : Tests.System K}
    {X : I → Type*} [∀ i, TopologicalSpace (X i)] [Fintype ι]

/-- Corollary open with the actual fixed-space positivity calculation.
The input for the difference tensor is the contraction computing its
self-pairing before and after the assignment of the model tensors. -/
theorem open_fixed (χ : testAlgebra G →+* ℝ) (z : T → testAlgebra G)
    (Q : Constraints X T (χ ∘ z)) (x : ∀ i, X i) (hx : ∀ t, Q.q t x = χ (z t))
    (W : Slot ι) {V : Type*} [AddCommGroup V] [Module K V]
    (b : V →ₗ[K] V →ₗ[K] K) (u : V) (w : (∀ i, X i) → ι → ℂ)
    (fixed : W.J (w x) = w x)
    (norm : ∃ t, (z t).val = b u u ∧ ∀ y, Q.q t y = (W.g (w y) (w y)).re)
    (h : u = 0) : w x = 0 := by
  obtain ⟨t,ht,he⟩ := norm
  have hz : z t = 0 := Subtype.ext (by rw [ht,h,map_zero]; rfl)
  by_contra hn
  have hp := W.positive _ fixed hn
  rw [← he,hx,hz,map_zero] at hp
  exact lt_irrefl _ hp

end Nilsson.Compact

#print axioms Nilsson.Compact.open_fixed
