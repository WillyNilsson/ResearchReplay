import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# BookSecondVariation

Finite Hessian kernel obstruction for a bipartite component
(BookCone.tex, subsection "A second variation excludes bipartite components").

* `pair_zero_of_isotropic`, `kernel_of_nonpos`: for a symmetric bilinear form `H`
  that is nonpositive on all vectors, two test vectors whose quadratic values sum
  to zero lie in the kernel of `H`.
* `contraction_ne_zero`: the scalar contradiction. With coefficients of one strict
  sign, crossings `t j ∈ [-1,1]`, positive projected squared lengths `n j`, and at
  least one interior crossing, the weighted sum of `(t+1)(t-1) n` is nonzero.
* `bipartite_obstruction`: combines the two. If the pairing of a kernel vector
  against a test vector equals this sum, we obtain `False`.

The geometric identity
`(P_i - a)ᵀ Q(P_i - P_j) (P_i - b) = (t+1)(t-1)|Q(P_i - P_j) e|²`
is not formalized. It enters only through the hypothesis `hw` of
`bipartite_obstruction`, which is an explicit equality of the pairing.
-/

namespace BookSecondVariation

/-- A vector `u` with `H u u = 0` pairs to zero with every vector,
when `H` is symmetric and negative semidefinite. -/
theorem pair_zero_of_isotropic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, H x y = H y x)
    (hneg : ∀ x, H x x ≤ 0) (u : V) (hu : H u u = 0) (w : V) : H u w = 0 := by
  have key : H ((1 - H w w) • u + (H u w) • w) ((1 - H w w) • u + (H u w) • w)
      = (H u w) ^ 2 * (2 - H w w) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hu, hsymm w u]
    ring
  have h1 := hneg ((1 - H w w) • u + (H u w) • w)
  rw [key] at h1
  have hb := hneg w
  have h2 : (H u w) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (H u w), mul_nonneg (sq_nonneg (H u w)) (neg_nonneg.mpr hb)]
  have h3 : (H u w) ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3

/-- Kernel step: two test vectors with `H u u + H v v = 0` both lie in the kernel. -/
theorem kernel_of_nonpos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, H x y = H y x)
    (hneg : ∀ x, H x x ≤ 0) (u v : V) (hsum : H u u + H v v = 0) :
    (∀ w, H u w = 0) ∧ (∀ w, H v w = 0) := by
  have hu' := hneg u
  have hv' := hneg v
  have hu : H u u = 0 := by linarith
  have hv : H v v = 0 := by linarith
  exact ⟨pair_zero_of_isotropic H hsymm hneg u hu,
    pair_zero_of_isotropic H hsymm hneg v hv⟩

/-- Scalar contraction contradiction over a finite set. -/
theorem contraction_ne_zero {ι : Type*} (s : Finset ι) (c t n : ι → ℝ)
    (hsign : (∀ j ∈ s, 0 < c j) ∨ (∀ j ∈ s, c j < 0))
    (ht : ∀ j ∈ s, -1 ≤ t j ∧ t j ≤ 1)
    (hn : ∀ j ∈ s, 0 < n j)
    (hint : ∃ j ∈ s, -1 < t j ∧ t j < 1) :
    ∑ j ∈ s, c j * ((t j + 1) * (t j - 1) * n j) ≠ 0 := by
  have hg : ∀ j ∈ s, 0 ≤ (t j + 1) * (1 - t j) * n j := fun j hj =>
    mul_nonneg (mul_nonneg (by linarith [(ht j hj).1]) (by linarith [(ht j hj).2]))
      (hn j hj).le
  obtain ⟨j0, hj0, hlo, hhi⟩ := hint
  have hg0 : 0 < (t j0 + 1) * (1 - t j0) * n j0 :=
    mul_pos (mul_pos (by linarith) (by linarith)) (hn j0 hj0)
  have hrw : ∀ j, c j * ((t j + 1) * (t j - 1) * n j)
      = -(c j * ((t j + 1) * (1 - t j) * n j)) := fun j => by ring
  rcases hsign with hpos | hneg
  · have hlt : ∑ j ∈ s, c j * ((t j + 1) * (t j - 1) * n j) < ∑ j ∈ s, (0:ℝ) := by
      apply Finset.sum_lt_sum
      · intro j hj
        rw [hrw]
        have := mul_nonneg (hpos j hj).le (hg j hj)
        linarith
      · refine ⟨j0, hj0, ?_⟩
        rw [hrw]
        have := mul_pos (hpos j0 hj0) hg0
        linarith
    rw [Finset.sum_const_zero] at hlt
    exact hlt.ne
  · have hlt : ∑ j ∈ s, (0:ℝ) < ∑ j ∈ s, c j * ((t j + 1) * (t j - 1) * n j) := by
      apply Finset.sum_lt_sum
      · intro j hj
        rw [hrw]
        have h := mul_nonneg (neg_nonneg.mpr (hneg j hj).le) (hg j hj)
        rw [neg_mul] at h
        linarith
      · refine ⟨j0, hj0, ?_⟩
        rw [hrw]
        have h := mul_pos (neg_pos.mpr (hneg j0 hj0)) hg0
        rw [neg_mul] at h
        linarith
    rw [Finset.sum_const_zero] at hlt
    exact hlt.ne'

/-- Combined obstruction. `H` is symmetric and negative semidefinite, and
`H u u + H v v = 0`. If the pairing `H u w` equals the weighted sum of
`(t+1)(t-1)·normsq` under the sign, crossing and positivity hypotheses, then we
get a contradiction. The geometric identity giving `hw` is an explicit hypothesis. -/
theorem bipartite_obstruction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, H x y = H y x)
    (hneg : ∀ x, H x x ≤ 0) (u v w : V) (hsum : H u u + H v v = 0)
    {ι : Type*} (s : Finset ι) (c t n : ι → ℝ)
    (hsign : (∀ j ∈ s, 0 < c j) ∨ (∀ j ∈ s, c j < 0))
    (ht : ∀ j ∈ s, -1 ≤ t j ∧ t j ≤ 1)
    (hn : ∀ j ∈ s, 0 < n j)
    (hint : ∃ j ∈ s, -1 < t j ∧ t j < 1)
    (hw : H u w = ∑ j ∈ s, c j * ((t j + 1) * (t j - 1) * n j)) : False := by
  have h0 := (kernel_of_nonpos H hsymm hneg u v hsum).1 w
  rw [hw] at h0
  exact contraction_ne_zero s c t n hsign ht hn hint h0

end BookSecondVariation

#print axioms BookSecondVariation.kernel_of_nonpos
#print axioms BookSecondVariation.contraction_ne_zero
#print axioms BookSecondVariation.bipartite_obstruction
