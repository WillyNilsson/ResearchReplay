import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Abstract rank-one perturbation criterion at eigenvalue one.

Setting: `V` is a real vector space, `N : V →ₗ V` with `N ∘ N = 0`, `j ≠ 0`, and
`φ` a linear form. The perturbed map is `T v = N v + c φ(v) • j`.
In the manuscript `N = N(1)` and `φ = jᵀ`, so `φ (j + N j) = jᵀ (I + N(1)) j`.
No Perron–Frobenius theory is used. The asymptotic analysis of the paper
(the limit `x ↓ 0` and the expansion of `h_t`) is not formalized here.
-/

namespace BeauvilleSimple

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The rank-one perturbation `v ↦ N v + c φ(v) • j`. -/
def pert (N : V →ₗ[ℝ] V) (φ : V →ₗ[ℝ] ℝ) (j : V) (c : ℝ) (v : V) : V :=
  N v + (c * φ v) • j

/-- Every fixed vector equals `(c φ v) • (j + N j)`. -/
theorem fixed_eq (N : V →ₗ[ℝ] V) (φ : V →ₗ[ℝ] ℝ) (j : V) (c : ℝ)
    (hN : ∀ v, N (N v) = 0) (v : V) (h : pert N φ j c v = v) :
    v = (c * φ v) • (j + N j) := by
  unfold pert at h
  have h1 : N v = (c * φ v) • N j := by
    have h2 := congrArg N h
    rw [map_add, map_smul, hN, zero_add] at h2
    exact h2.symm
  rw [h1] at h
  exact (h.symm.trans (add_comm _ _)).trans (smul_add _ _ _).symm

-- Scope: all fixed vectors of the perturbation are proportional to `j + N j`.
theorem fixed_proportional (N : V →ₗ[ℝ] V) (φ : V →ₗ[ℝ] ℝ) (j : V) (c : ℝ)
    (hN : ∀ v, N (N v) = 0) (v : V) (h : pert N φ j c v = v) :
    ∃ a : ℝ, v = a • (j + N j) :=
  ⟨_, fixed_eq N φ j c hN v h⟩

-- Scope: the perturbation has a nonzero fixed vector iff `c * φ (j + N j) = 1`.
theorem fixed_iff (N : V →ₗ[ℝ] V) (φ : V →ₗ[ℝ] ℝ) (j : V) (c : ℝ)
    (hN : ∀ v, N (N v) = 0) (hj : j ≠ 0) :
    (∃ v : V, v ≠ 0 ∧ pert N φ j c v = v) ↔ c * φ (j + N j) = 1 := by
  constructor
  · rintro ⟨v, hv, h⟩
    have e := fixed_eq N φ j c hN v h
    have ha : c * φ v ≠ 0 := by
      intro h0
      apply hv
      rw [e, h0, zero_smul]
    have hφ : φ v = (c * φ v) * φ (j + N j) := by
      conv_lhs => rw [e]
      rw [map_smul, smul_eq_mul]
    have hm : (c * φ v) * (c * φ (j + N j) - 1) = 0 := by
      linear_combination (-c) * hφ
    rcases mul_eq_zero.1 hm with h0 | h0
    · exact absurd h0 ha
    · linarith
  · intro h
    refine ⟨j + N j, ?_, ?_⟩
    · intro hw
      have h2 := congrArg N hw
      rw [map_add, hN, add_zero, map_zero] at h2
      rw [h2, add_zero] at hw
      exact hj hw
    · unfold pert
      rw [h, one_smul, map_add, hN, add_zero, add_comm]

/-- Scalar crossing: with `c = 8/u³`, `c * s = 1 ↔ u³ = 8 s`. -/
theorem crossing_scalar (u : ℝ) (hu : 0 < u) (s : ℝ) :
    (8 / u ^ 3) * s = 1 ↔ u ^ 3 = 8 * s := by
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu.ne'
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hu3]
  constructor <;> intro h <;> linarith

-- Scope: the u³ crossing; for `c = 8/u³` a nonzero fixed vector exists iff
-- `u³ = 8 φ (j + N j)` (i.e. `u_*³ = 8 jᵀ(I + N(1)) j` when `φ = jᵀ`).
theorem crossing (N : V →ₗ[ℝ] V) (φ : V →ₗ[ℝ] ℝ) (j : V) (u : ℝ) (hu : 0 < u)
    (hN : ∀ v, N (N v) = 0) (hj : j ≠ 0) :
    (∃ v : V, v ≠ 0 ∧ pert N φ j (8 / u ^ 3) v = v) ↔ u ^ 3 = 8 * φ (j + N j) := by
  rw [fixed_iff N φ j _ hN hj]
  exact crossing_scalar u hu _

end BeauvilleSimple

#print axioms BeauvilleSimple.fixed_proportional
#print axioms BeauvilleSimple.fixed_iff
#print axioms BeauvilleSimple.crossing
