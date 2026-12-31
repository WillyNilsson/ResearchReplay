module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Nilsson.FiniteCycleCoordinates
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Algebra.Rat

/-! # The common cutoff calculation for the two projector conventions -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module Finset
open scoped TensorProduct

def cut (p : ℕ → ℕ) (N t : ℕ) := ∑ i ∈ range (min t N + 1), p (t-i)

/-- A numerical rank, computed in diagonal invariant sectors after
extension to the characteristic-zero splitting field. -/
structure Sectors (K J : Type*) [Field K] [CharZero K] where
  R : Type
  [group : AddCommGroup R]
  [mod : Module ℚ R]
  [finite : FiniteDimensional ℚ R]
  V : J → Type
  [groups : ∀ i, AddCommGroup (V i)]
  [mods : ∀ i, Module K (V i)]
  [dims : ∀ i, FiniteDimensional K (V i)]
  split : (K ⊗[ℚ] R) ≃ₗ[K] (∀ i, V i)

namespace Sectors

variable {K J : Type*} [Field K] [CharZero K] (S : Sectors K J)
attribute [local instance] Sectors.group Sectors.mod Sectors.finite
  Sectors.groups Sectors.mods Sectors.dims

def rank := finrank ℚ S.R

theorem rank_eq [Fintype J] : S.rank = ∑ j, finrank K (S.V j) := by
  have he := S.split.finrank_eq
  rw [Module.finrank_baseChange,Module.finrank_pi_fintype] at he
  exact he

end Sectors

theorem cut_eq (p : ℕ → ℕ) (N t : ℕ) :
    cut p N t = ∑ i : Fin (t+1), if i.val ≤ N then p (t-i.val) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ N then p (t-i) else 0),← sum_filter]
  have he : (range (t+1)).filter (fun i => i ≤ N) = range (min t N+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he,cut]

theorem cut_odd (p : ℕ → ℕ) (N t : ℕ) :
    cut p N t = ∑ i : Fin (2*t+1),
      if ∃ k ≤ N, 2*k = i.val then p (t-i.val/2) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if ∃ k ≤ N, 2*k = i then p (t-i/2) else 0),
    ← sum_filter,cut]
  apply sum_bij (fun i _ => 2*i)
  · intro i hi
    rw [mem_range] at hi
    rw [mem_filter,mem_range]
    exact ⟨by omega,i,by omega,rfl⟩
  · intro i _ j _ he
    omega
  · intro i hi
    rw [mem_filter,mem_range] at hi
    obtain ⟨hi,k,hk,rfl⟩ := hi
    exact ⟨k,mem_range.mpr (by omega),rfl⟩
  · intro i _
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem cut_agree (p : ℕ → ℕ) {N M t : ℕ} (hm : N ≤ M) (ht : t ≤ N) :
    cut p M t = cut p N t := by
  rw [cut,cut,min_eq_left (ht.trans hm),min_eq_left ht]

theorem cut_diff (p : ℕ → ℕ) (hp : p 0 = 1) {N M : ℕ} (hm : N < M) :
    cut p M (N+1) = cut p N (N+1) + 1 := by
  rw [cut,cut,min_eq_left hm,min_eq_right (by omega),sum_range_succ,
    Nat.sub_self,hp]

end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Sectors.rank_eq
#print axioms Nilsson.FiniteCycle.cut_odd
#print axioms Nilsson.FiniteCycle.cut_diff
