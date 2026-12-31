module

public import Nilsson.FourSharpLattice
public import Mathlib.Algebra.Group.Action.Basic

/-! # Extending multiplicities on one embedding to Galois orbits of pairs -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice

open Finset

variable {G E F : Type*} [Group G] [MulAction G E] [MulAction G F]

def Compatible (G : Type*) [Group G] [MulAction G E] [MulAction G F]
    (m : E → F → ℕ) := ∀ g : G, ∀ x t, m (g • x) (g • t) = m x t

theorem extend_unique (τ : F) (trans : ∀ t : F, ∃ g : G, g • τ = t)
    (a : E → ℕ) (stable : ∀ g : G, g • τ = τ → ∀ x, a (g • x) = a x) :
    ∃! m : E → F → ℕ, Compatible G m ∧ ∀ x, m x τ = a x := by
  have ht := trans
  choose p hp using ht
  let m := fun x t => a ((p t)⁻¹ • x)
  have he (g : G) (x : E) : m (g • x) (g • τ) = a x := by
    have hh := stable ((p (g • τ))⁻¹*g)
      (by rw [mul_smul]; exact inv_smul_eq_iff.mpr (hp _).symm) x
    rw [mul_smul] at hh
    exact hh
  refine ⟨m,⟨?_,?_⟩,?_⟩
  · intro g x t
    obtain ⟨h,rfl⟩ := trans t
    obtain ⟨y,rfl⟩ := (MulAction.toPerm h).surjective x
    change m (g • h • y) (g • h • τ) = m (h • y) (h • τ)
    rw [← mul_smul,← mul_smul,he,he]
  · intro x
    simpa using he 1 x
  rintro n ⟨hn,hτ⟩
  funext x t
  obtain ⟨h,rfl⟩ := trans t
  obtain ⟨y,rfl⟩ := (MulAction.toPerm h).surjective x
  change n (h • y) (h • τ) = m (h • y) (h • τ)
  rw [hn,hτ,he]

theorem same_size [Fintype E] {m : E → F → ℕ} (h : Compatible G m)
    (τ : F) (g : G) : (∑ x, m x (g • τ)) = ∑ x, m x τ := by
  rw [← Equiv.sum_comp (MulAction.toPerm g) (fun x => m x (g • τ))]
  exact sum_congr rfl fun x _ => h g x τ

end Nilsson.FourSharp.Lattice

#print axioms Nilsson.FourSharp.Lattice.extend_unique
#print axioms Nilsson.FourSharp.Lattice.same_size
