import Cube.Imports
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A trace estimate for a subspace of weight vectors on a finite set. -/

namespace Cube.Chord

open Finset Module
noncomputable section

variable {M I : Type*} [Fintype M] [Fintype I]

lemma complete (f : M → ℝ) :
    ∑ x, ∑ y, (f y - f x) ^ 2 ≤ 2 * Fintype.card M * ∑ x, f x ^ 2 := by
  have he : ∀ x, (∑ y, (f y - f x) ^ 2) =
      (∑ y, f y ^ 2) - 2 * (∑ y, f y) * f x + Fintype.card M * f x ^ 2 := by
    intro x
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul]
  nlinarith [sq_nonneg (∑ y, f y)]

variable {W : Submodule ℝ (EuclideanSpace ℝ M)}

lemma sq_coe (v : W) : ‖v‖ ^ 2 = ∑ z, (v.val z) ^ 2 := by
  simp only [Submodule.coe_norm, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

variable (b : OrthonormalBasis I ℝ W)

def energy (x y : M) : ℝ := ∑ i, ((b i).val y - (b i).val x) ^ 2

lemma energy_nonneg (x y : M) : 0 ≤ energy b x y :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma energy_symm (x y : M) : energy b x y = energy b y x := by
  exact sum_congr rfl fun _ _ => sub_sq_comm _ _

lemma total : ∑ x, ∑ y, energy b x y ≤
    2 * (Fintype.card M : ℝ) * Fintype.card I := by
  calc
    _ = ∑ i, ∑ x, ∑ y, ((b i).val y - (b i).val x) ^ 2 := by
      unfold energy
      conv_lhs => arg 2; ext x; rw [sum_comm]
      rw [sum_comm]
    _ ≤ ∑ _i : I, 2 * (Fintype.card M : ℝ) := by
      apply sum_le_sum
      intro i _
      have h := complete (b i).val
      rw [← sq_coe, b.orthonormal.norm_eq_one] at h
      simpa using h
    _ = _ := by simp [mul_comm]

lemma expand (v : W) (x : M) :
    v.val x = ∑ i, b.repr v i * (b i).val x := by
  have h := congrArg (fun u : W => u.val x) (b.sum_repr v)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum,
    sum_apply, PiLp.smul_apply, smul_eq_mul] using h.symm

lemma edge (v : W) (x y : M) :
    (v.val y - v.val x) ^ 2 ≤ ‖v‖ ^ 2 * energy b x y := by
  have h : ‖v‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    have hh := EuclideanSpace.norm_sq_eq (b.repr v)
    simpa only [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs] using hh
  rw [expand b v y, expand b v x, ← sum_sub_distrib, h]
  simp_rw [← mul_sub]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end

end Cube.Chord
