module

public import Nilsson.FourSharpLattice
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# A faithful transitive monomial representation detects normal subgroups

This is the representation argument of Corollary gallist. The
cubic inertia factors act by independent nontrivial scalings and
the large group permutes their lines transitively.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice

open Finset Module
open scoped Classical

variable {G K W D : Type*} [Group G] [Field K] [AddCommGroup W] [Module K W]
    [Fintype D]

structure Monomial (ρ : G →* (W ≃ₗ[K] W)) (u : Basis D K W) : Prop where
  faithful : Function.Injective ρ
  axis : ∀ i, ∃ (g : G) (a : K), a ≠ 1 ∧ ρ g (u i) = a • u i ∧
    ∀ j, j ≠ i → ρ g (u j) = u j
  transitive : ∀ i j, ∃ (g : G) (a : K), a ≠ 0 ∧ ρ g (u i) = a • u j

namespace Monomial

variable {ρ : G →* (W ≃ₗ[K] W)} {u : Basis D K W} (M : Monomial ρ u)

def fixed (ρ : G →* (W ≃ₗ[K] W)) (H : Subgroup G) : Submodule K W where
  carrier := {x | ∀ h ∈ H, ρ h x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {x y} hx hy h hh => by rw [map_add,hx h hh,hy h hh]
  smul_mem' := fun a x hx h hh => by rw [map_smul,hx h hh]

theorem stable {H : Subgroup G} (h : H.Normal) {x : W} (hx : x ∈ fixed ρ H)
    (g : G) : ρ g x ∈ fixed ρ H := by
  intro t ht
  have hh := hx _ (h.conj_mem t ht g⁻¹)
  rw [inv_inv,map_mul,map_mul,map_inv] at hh
  change (ρ g).symm (ρ t (ρ g x)) = x at hh
  exact ((ρ g).symm_apply_eq).mp hh

include M in
theorem extract {H : Subgroup G} (h : H.Normal) {x : W} (hx : x ∈ fixed ρ H)
    (hn : x ≠ 0) : ∃ i, u i ∈ fixed ρ H := by
  have hh : ∃ i, u.repr x i ≠ 0 := by
    by_contra! hh
    exact hn (u.repr.injective (by ext i; simp [hh]))
  obtain ⟨i,hi⟩ := hh
  obtain ⟨g,a,ha,hg,hg'⟩ := M.axis i
  have he : ρ g x - x = (u.repr x i * (a-1)) • u i := by
    calc
      _ = ρ g (∑ j, u.repr x j • u j) - ∑ j, u.repr x j • u j := by rw [u.sum_repr]
      _ = _ := by
        rw [map_sum,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ i)]
        · rw [map_smul,hg,smul_smul,mul_sub,mul_one,sub_smul]
        intro j _ hj
        rw [map_smul,hg' j hj,sub_self]
  have hs := (fixed ρ H).sub_mem (stable h hx g) hx
  rw [he] at hs
  exact ⟨i,((fixed ρ H).smul_mem_iff (mul_ne_zero hi (sub_ne_zero.mpr ha))).mp hs⟩

include M in
theorem detect {H : Subgroup G} (h : H.Normal) {x : W}
    (hx : x ∈ fixed ρ H) (hn : x ≠ 0) : H = ⊥ := by
  obtain ⟨i,hi⟩ := M.extract h hx hn
  have hall (j : D) : u j ∈ fixed ρ H := by
    obtain ⟨g,a,ha,hg⟩ := M.transitive i j
    have hs := stable h hi g
    rw [hg] at hs
    exact ((fixed ρ H).smul_mem_iff ha).mp hs
  apply eq_bot_iff.mpr
  intro t ht
  change t = 1
  apply M.faithful
  rw [map_one]
  apply LinearEquiv.toLinearMap_injective
  exact u.ext (fun j => hall j t ht)

end Monomial
end Nilsson.FourSharp.Lattice

#print axioms Nilsson.FourSharp.Lattice.Monomial.extract
#print axioms Nilsson.FourSharp.Lattice.Monomial.detect
