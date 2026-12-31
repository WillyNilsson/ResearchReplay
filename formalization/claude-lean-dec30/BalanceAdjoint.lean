import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# BalanceAdjoint

The linear-algebra core of the proof of (4) in Section 6 ("Exact ordinary rank at
the first possible failure").

* `V` is a real finite-dimensional inner product space.
* `T : I → End V` is an arbitrary family; `I` may be infinite.
* `U i` is the adjoint of `T i`, that is, `⟪T i x, y⟫ = ⟪x, U i y⟫`.

We prove the following.

1. Some finite subset `s ⊆ I` has the same joint kernel. To find it, minimise the
   natural number `finrank` over finsets. If the joint kernel were not reached,
   adjoining a single map would strictly decrease the dimension.
2. The kernel of `∑_{i∈s} U i ∘ T i` is exactly the full joint kernel.
3. Hence, by rank–nullity, this sum has maximum rank among all endomorphisms
   killing the joint kernel. This includes in particular all finite linear
   combinations of such endomorphisms.

The geometric step is not formalised here. It covers the polarisation, the Hodge
metric and the fact that the relevant maps are adjoint.
-/

namespace BalanceAdjoint

open scoped InnerProductSpace
open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {I : Type*}

/-- Joint kernel of the whole family. -/
def jointKer (T : I → V →ₗ[ℝ] V) : Submodule ℝ V := ⨅ i, LinearMap.ker (T i)

/-- Joint kernel of the subfamily indexed by a finset. -/
def finKer (T : I → V →ₗ[ℝ] V) (s : Finset I) : Submodule ℝ V :=
  ⨅ i ∈ s, LinearMap.ker (T i)

theorem mem_jointKer (T : I → V →ₗ[ℝ] V) (x : V) :
    x ∈ jointKer T ↔ ∀ i, T i x = 0 := by
  simp only [jointKer, Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_finKer (T : I → V →ₗ[ℝ] V) (s : Finset I) (x : V) :
    x ∈ finKer T s ↔ ∀ i ∈ s, T i x = 0 := by
  simp only [finKer, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Some finite subfamily has the same joint kernel. -/
theorem exists_finset_finKer_eq (T : I → V →ₗ[ℝ] V) :
    ∃ s : Finset I, finKer T s = jointKer T := by
  classical
  have hex : ∃ n, ∃ s : Finset I, finrank ℝ (finKer T s) = n := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  refine ⟨s, ?_⟩
  apply le_antisymm
  · intro x hx
    rw [mem_jointKer]
    by_contra h
    push_neg at h
    obtain ⟨j, hj⟩ := h
    have hlt : finKer T (insert j s) < finKer T s := by
      refine lt_of_le_of_ne ?_ ?_
      · intro y hy
        rw [mem_finKer] at hy ⊢
        intro i hi
        exact hy i (Finset.mem_insert_of_mem hi)
      · intro heq
        have hx' : x ∈ finKer T (insert j s) := by rw [heq]; exact hx
        rw [mem_finKer] at hx'
        exact hj (hx' j (Finset.mem_insert_self j s))
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Nat.find_min' hex ⟨insert j s, rfl⟩
    omega
  · intro x hx
    rw [mem_finKer]
    rw [mem_jointKer] at hx
    intro i _
    exact hx i

/-- The kernel of `∑_{i∈s} U i ∘ T i` is the joint kernel of the subfamily. -/
theorem ker_sum_adjoint_comp (T U : I → V →ₗ[ℝ] V)
    (hU : ∀ i x y, ⟪T i x, y⟫_ℝ = ⟪x, U i y⟫_ℝ) (s : Finset I) :
    LinearMap.ker (∑ i ∈ s, U i ∘ₗ T i) = finKer T s := by
  ext x
  rw [LinearMap.mem_ker, mem_finKer, LinearMap.sum_apply]
  constructor
  · intro h
    have h0 : ∑ i ∈ s, ⟪T i x, T i x⟫_ℝ = 0 := by
      have hz : ⟪∑ i ∈ s, (U i ∘ₗ T i) x, x⟫_ℝ = 0 := by
        rw [h, inner_zero_left]
      rw [sum_inner] at hz
      rw [← hz]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [LinearMap.comp_apply, hU i x (T i x)]
      exact real_inner_comm _ _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => real_inner_self_nonneg (x := T i x))).1 h0
    intro i hi
    exact inner_self_eq_zero.1 (hall i hi)
  · intro h
    apply Finset.sum_eq_zero
    intro i hi
    rw [LinearMap.comp_apply, h i hi, map_zero]

/-- Rank comparison: if `ker S = K`, then `S` has maximum rank among endomorphisms
killing `K`. -/
theorem finrank_range_le_of_ker (K : Submodule ℝ V) (S A : V →ₗ[ℝ] V)
    (hS : LinearMap.ker S = K) (hA : K ≤ LinearMap.ker A) :
    finrank ℝ (LinearMap.range A) ≤ finrank ℝ (LinearMap.range S) := by
  have e1 := LinearMap.finrank_range_add_finrank_ker A
  have e2 := LinearMap.finrank_range_add_finrank_ker S
  have hm := Submodule.finrank_mono hA
  rw [hS] at e2
  omega

/- Scope: the principal theorem. `I` is arbitrary, possibly infinite. Some finite
subset `s` has the full joint kernel. The kernel of `∑_{i∈s} U i ∘ T i` is exactly
the joint kernel. This sum has maximum rank among all endomorphisms killing the
joint kernel, which includes all finite linear combinations of such maps. -/
theorem balance_adjoint_main (T U : I → V →ₗ[ℝ] V)
    (hU : ∀ i x y, ⟪T i x, y⟫_ℝ = ⟪x, U i y⟫_ℝ) :
    ∃ s : Finset I, finKer T s = jointKer T ∧
      LinearMap.ker (∑ i ∈ s, U i ∘ₗ T i) = jointKer T ∧
      ∀ A : V →ₗ[ℝ] V, jointKer T ≤ LinearMap.ker A →
        finrank ℝ (LinearMap.range A) ≤
          finrank ℝ (LinearMap.range (∑ i ∈ s, U i ∘ₗ T i)) := by
  obtain ⟨s, hs⟩ := exists_finset_finKer_eq T
  have hker : LinearMap.ker (∑ i ∈ s, U i ∘ₗ T i) = jointKer T := by
    rw [ker_sum_adjoint_comp T U hU s, hs]
  refine ⟨s, hs, hker, ?_⟩
  intro A hA
  exact finrank_range_le_of_ker (jointKer T) _ A hker hA

/- Scope: the explicit finite-linear-combination form of the maximality statement. -/
theorem balance_adjoint_lincomb (T U : I → V →ₗ[ℝ] V)
    (hU : ∀ i x y, ⟪T i x, y⟫_ℝ = ⟪x, U i y⟫_ℝ) :
    ∃ s : Finset I, LinearMap.ker (∑ i ∈ s, U i ∘ₗ T i) = jointKer T ∧
      ∀ {J : Type*} (t : Finset J) (c : J → ℝ) (B : J → V →ₗ[ℝ] V),
        (∀ j ∈ t, jointKer T ≤ LinearMap.ker (B j)) →
        finrank ℝ (LinearMap.range (∑ j ∈ t, c j • B j)) ≤
          finrank ℝ (LinearMap.range (∑ i ∈ s, U i ∘ₗ T i)) := by
  obtain ⟨s, _, hker, hmax⟩ := balance_adjoint_main T U hU
  refine ⟨s, hker, ?_⟩
  intro J t c B hB
  apply hmax
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  have hx' : B j x = 0 := hB j hj hx
  rw [LinearMap.smul_apply, hx', smul_zero]

#print axioms BalanceAdjoint.balance_adjoint_main
#print axioms BalanceAdjoint.balance_adjoint_lincomb

end BalanceAdjoint
