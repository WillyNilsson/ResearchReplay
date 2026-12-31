import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace SliceGram

/-- Strict diagonal dominance (by rows) forces the right kernel to be trivial. -/
theorem kernel_eq_zero {I : Type*} [Fintype I] [DecidableEq I] (M : I → I → ℚ)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i|)
    (x : I → ℚ) (hx : ∀ i, ∑ j, M i j * x j = 0) : x = 0 := by
  funext k
  show x k = 0
  by_contra hk
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |x j|) ⟨k, Finset.mem_univ k⟩
  have hxk : 0 < |x k| := abs_pos.mpr hk
  have hxi : 0 < |x i| := lt_of_lt_of_le hxk (hi k (Finset.mem_univ k))
  have hrow := hx i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
  have h1 : M i i * x i = -(∑ j ∈ Finset.univ.erase i, M i j * x j) := by linarith
  have h2 : |M i i| * |x i| ≤ (∑ j ∈ Finset.univ.erase i, |M i j|) * |x i| := by
    rw [← abs_mul, h1, abs_neg, Finset.sum_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (abs_nonneg _)
  have h3 := mul_lt_mul_of_pos_right (hdom i) hxi
  linarith

/-- The 3×3 contraction matrix: |diagonal| = N^2, |off-diagonal| = N, N > 2,
with arbitrary (possibly nonsymmetric) signs, is strictly diagonally dominant. -/
theorem three_dominant (M : Fin 3 → Fin 3 → ℚ) (N : ℚ) (hN : 2 < N)
    (hdiag : ∀ i, |M i i| = N ^ 2) (hoff : ∀ i j, i ≠ j → |M i j| = N) :
    ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i| := by
  intro i
  have hs : ∑ j ∈ Finset.univ.erase i, |M i j| = ∑ j ∈ Finset.univ.erase i, N :=
    Finset.sum_congr rfl (fun j hj => hoff i j (Ne.symm (Finset.ne_of_mem_erase hj)))
  have hc : ((Finset.univ : Finset (Fin 3)).erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)] <;> simp
  rw [hs, Finset.sum_const, hc, hdiag i, nsmul_eq_mul]
  have h2 : ((2 : ℕ) : ℚ) = 2 := by norm_num
  rw [h2]
  have hp : (0 : ℚ) < N * (N - 2) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Application: the right kernel of such a 3×3 matrix is zero. -/
theorem three_kernel_eq_zero (M : Fin 3 → Fin 3 → ℚ) (N : ℚ) (hN : 2 < N)
    (hdiag : ∀ i, |M i i| = N ^ 2) (hoff : ∀ i j, i ≠ j → |M i j| = N)
    (x : Fin 3 → ℚ) (hx : ∀ i, ∑ j, M i j * x j = 0) : x = 0 :=
  kernel_eq_zero M (three_dominant M N hN hdiag hoff) x hx

/-- General: vectors whose test matrix φ i (v j) is strictly diagonally dominant
are linearly independent. -/
theorem linIndep_of_dominant {I : Type*} [Fintype I] [DecidableEq I]
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (v : I → V) (φ : I → (V →ₗ[ℚ] ℚ))
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |φ i (v j)| < |φ i (v i)|) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hx : ∀ i, ∑ j, φ i (v j) * g j = 0 := by
    intro i
    have h := congrArg (φ i) hg
    rw [map_sum, map_zero] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h0 := kernel_eq_zero (fun i j => φ i (v j)) hdom g hx
  intro i
  exact congrFun h0 i

/-- Scope: three vectors in an abstract ℚ-vector space with linear tests φ i whose
pairings φ i (v j) have |diagonal| = N^2, |off-diagonal| = N, N > 2 (any signs)
are linearly independent (the three pairings are numerically independent). -/
theorem three_pairings_independent {V : Type*} [AddCommGroup V] [Module ℚ V]
    (v : Fin 3 → V) (φ : Fin 3 → (V →ₗ[ℚ] ℚ)) (N : ℚ) (hN : 2 < N)
    (hdiag : ∀ i, |φ i (v i)| = N ^ 2)
    (hoff : ∀ i j, i ≠ j → |φ i (v j)| = N) :
    LinearIndependent ℚ v :=
  linIndep_of_dominant v φ (three_dominant (fun i j => φ i (v j)) N hN hdiag hoff)

#print axioms SliceGram.kernel_eq_zero
#print axioms SliceGram.three_kernel_eq_zero
#print axioms SliceGram.three_pairings_independent

end SliceGram
