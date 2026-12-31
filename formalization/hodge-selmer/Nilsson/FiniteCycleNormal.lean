module

public import Nilsson.FiniteCycleLast

/-!
# Connected monodromy and the support of the moving summand

Normality makes the fixed space invariant under the entire group.
The complementary hidden space is fixed pointwise by monodromy.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

def NormalIn (H G : Subgroup (E ≃ₗ[K] E)) : Prop :=
  ∀ g ∈ G, ∀ h ∈ H, g*h*g⁻¹ ∈ H

def fixed (H : Subgroup (E ≃ₗ[K] E)) : Submodule K E where
  carrier := {x | ∀ h ∈ H, h x = x}
  zero_mem' := fun h _ => map_zero h
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add,hx _ hg,hy _ hg]
  smul_mem' := by
    intro c x hx g hg
    rw [map_smul,hx _ hg]

variable {H G : Subgroup (E ≃ₗ[K] E)}

theorem fixed_zero (large : Simple G ⊤)
    (moves : ∃ h ∈ H, ∃ x, h x ≠ x) (normal : NormalIn H G) : fixed H = ⊥ := by
  have stable (g) (hg : g ∈ G) (x : E) (hx : x ∈ fixed H) : g x ∈ fixed H := by
    intro h hh
    have hc := normal _ (G.inv_mem hg) h hh
    rw [inv_inv] at hc
    have ht := hx _ hc
    change g.symm (h (g x)) = x at ht
    exact (g.symm_apply_eq).mp ht
  apply (large (fixed H) le_top stable).resolve_right
  intro he
  obtain ⟨h,hh,x,hx⟩ := moves
  have ht : x ∈ fixed H := by rw [he]; trivial
  exact hx (ht h hh)

/-- Corollary normal. H is the connected monodromy image on E.
For defect zero its full classical description is the determinant
kernel in G. The symplectic case uses the trivial determinant. -/
theorem normal_iff (large : Simple G ⊤)
    (moves : ∃ h ∈ H, ∃ x, h x ≠ x) (T : Submodule K E) (trivial : T ≤ fixed H)
    (s : ℕ) [FiniteDimensional K E] (size : finrank K T = s)
    (det : (E ≃ₗ[K] E) →* K)
    (full : s = 0 → ∀ g, g ∈ H ↔ g ∈ G ∧ det g = 1) :
    NormalIn H G ↔ s = 0 := by
  constructor
  · intro hn
    rw [fixed_zero large moves hn] at trivial
    rw [← size,eq_bot_iff.mpr trivial,finrank_bot]
  intro hs g hg h hh
  obtain ⟨hh,he⟩ := (full hs h).mp hh
  apply (full hs _).mpr
  refine ⟨G.mul_mem (G.mul_mem hg hh) (G.inv_mem hg),?_⟩
  rw [map_mul,map_mul,he,mul_one,← map_mul,mul_inv_cancel,map_one]

end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.normal_iff
