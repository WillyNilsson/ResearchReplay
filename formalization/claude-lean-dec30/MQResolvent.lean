-- Module: MQResolvent
-- Scope: for arbitrary b i j ≥ 0 and 0 ≤ w i j ≤ 1 (no symmetry assumed), the system
-- (1 + ∑ j, b i j) * g i - ∑ j, b i j * w i j * g j = v i has a unique solution for
-- every real v. It is nonnegative when v ≥ 0 and strictly positive when v > 0.
-- The proof uses a finite minimum principle and finite-dimensional
-- injectivity ⇒ surjectivity. No Neumann series is used.
-- Nonemptiness of the index type is not needed; the statements hold for any Fintype.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MQResolvent

open Finset

variable {ι : Type*} [Fintype ι]

/-- The resolvent-type linear operator `L`. -/
def Lmap (b w : ι → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun g i := (1 + ∑ j, b i j) * g i - ∑ j, b i j * w i j * g j
  map_add' g h := by
    funext i
    simp only [Pi.add_apply]
    rw [show ∑ j, b i j * w i j * (g j + h j)
        = ∑ j, b i j * w i j * g j + ∑ j, b i j * w i j * h j from by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)]
    ring
  map_smul' c g := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show ∑ j, b i j * w i j * (c * g j) = c * ∑ j, b i j * w i j * g j from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)]
    ring

theorem Lmap_apply (b w : ι → ι → ℝ) (g : ι → ℝ) (i : ι) :
    Lmap b w g i = (1 + ∑ j, b i j) * g i - ∑ j, b i j * w i j * g j := rfl

/-- Finite minimum principle: `L g ≥ 0` implies `g ≥ 0`. -/
theorem min_principle (b w : ι → ι → ℝ) (hb : ∀ i j, 0 ≤ b i j)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ 1) (g : ι → ℝ)
    (h : ∀ i, 0 ≤ (1 + ∑ j, b i j) * g i - ∑ j, b i j * w i j * g j) :
    ∀ i, 0 ≤ g i := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨k, hk⟩ := hneg
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ g ⟨k, Finset.mem_univ k⟩
  have hm : g i0 < 0 := lt_of_le_of_lt (hi0 k (Finset.mem_univ k)) hk
  have hsum : g i0 * ∑ j, b i0 j ≤ ∑ j, b i0 j * w i0 j * g j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h1 : g i0 ≤ g j := hi0 j (Finset.mem_univ j)
    have e1 := mul_nonneg (hw0 i0 j) (sub_nonneg.mpr h1)
    have e2 := mul_nonneg (sub_nonneg.mpr (hw1 i0 j)) (le_of_lt (neg_pos.mpr hm))
    have h2 : g i0 ≤ w i0 j * g j := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (hb i0 j)
    calc g i0 * b i0 j = b i0 j * g i0 := mul_comm _ _
      _ ≤ b i0 j * (w i0 j * g j) := h3
      _ = b i0 j * w i0 j * g j := by ring
  have hi := h i0
  have he : (1 + ∑ j, b i0 j) * g i0 = g i0 + g i0 * ∑ j, b i0 j := by ring
  linarith

/-- Existence and uniqueness of the solution of `L g = v`. -/
theorem solve (b w : ι → ι → ℝ) (hb : ∀ i j, 0 ≤ b i j)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ 1) (v : ι → ℝ) :
    ∃! g : ι → ℝ, ∀ i, (1 + ∑ j, b i j) * g i - ∑ j, b i j * w i j * g j = v i := by
  have hinj : Function.Injective (Lmap b w) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h1 : ∀ i, 0 ≤ g i := min_principle b w hb hw0 hw1 g (fun i => by
      have := congrFun hg i
      rw [Lmap_apply] at this
      simp only [Pi.zero_apply] at this
      exact le_of_eq this.symm)
    have hg' : Lmap b w (-g) = 0 := by rw [map_neg, hg, neg_zero]
    have h2 : ∀ i, 0 ≤ (-g) i := min_principle b w hb hw0 hw1 (-g) (fun i => by
      have := congrFun hg' i
      rw [Lmap_apply] at this
      simp only [Pi.zero_apply] at this
      exact le_of_eq this.symm)
    funext i
    have a := h1 i
    have c := h2 i
    simp only [Pi.neg_apply] at c
    simp only [Pi.zero_apply]
    linarith
  have hsurj : Function.Surjective (Lmap b w) := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨g, hg⟩ := hsurj v
  refine ⟨g, fun i => by rw [← Lmap_apply b w g i, hg], fun g' hg' => hinj ?_⟩
  show Lmap b w g' = Lmap b w g
  rw [hg]
  funext i
  rw [Lmap_apply, hg' i]

/-- Any solution with `v ≥ 0` is nonnegative. -/
theorem solution_nonneg (b w : ι → ι → ℝ) (hb : ∀ i j, 0 ≤ b i j)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ 1) (v g : ι → ℝ)
    (hg : ∀ i, (1 + ∑ j, b i j) * g i - ∑ j, b i j * w i j * g j = v i)
    (hv : ∀ i, 0 ≤ v i) : ∀ i, 0 ≤ g i :=
  min_principle b w hb hw0 hw1 g (fun i => by rw [hg i]; exact hv i)

/-- Any solution with `v > 0` is strictly positive. -/
theorem solution_pos (b w : ι → ι → ℝ) (hb : ∀ i j, 0 ≤ b i j)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ 1) (v g : ι → ℝ)
    (hg : ∀ i, (1 + ∑ j, b i j) * g i - ∑ j, b i j * w i j * g j = v i)
    (hv : ∀ i, 0 < v i) : ∀ i, 0 < g i := by
  have hg0 := solution_nonneg b w hb hw0 hw1 v g hg (fun i => le_of_lt (hv i))
  intro i
  have hT : 0 ≤ ∑ j, b i j * w i j * g j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hb i j) (hw0 i j)) (hg0 j))
  have hS : 0 ≤ ∑ j, b i j := Finset.sum_nonneg (fun j _ => hb i j)
  have e := hg i
  have vi := hv i
  by_contra hc
  push_neg at hc
  have := mul_nonneg hS (neg_nonneg.mpr hc)
  nlinarith

-- Principal theorem. Scope: for any finite index type and arbitrary (not necessarily
-- symmetric) b ≥ 0, 0 ≤ w ≤ 1, and every real v, there is a unique g solving the finite-sum
-- equations. That g is ≥ 0 when v ≥ 0 and > 0 when v > 0.
theorem resolvent (b w : ι → ι → ℝ) (hb : ∀ i j, 0 ≤ b i j)
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i j, w i j ≤ 1) (v : ι → ℝ) :
    ∃! g : ι → ℝ,
      (∀ i, (1 + ∑ j, b i j) * g i - ∑ j, b i j * w i j * g j = v i) ∧
      ((∀ i, 0 ≤ v i) → ∀ i, 0 ≤ g i) ∧
      ((∀ i, 0 < v i) → ∀ i, 0 < g i) := by
  obtain ⟨g, hg, huniq⟩ := solve b w hb hw0 hw1 v
  exact ⟨g, ⟨hg, solution_nonneg b w hb hw0 hw1 v g hg,
    solution_pos b w hb hw0 hw1 v g hg⟩, fun g' hg' => huniq g' hg'.1⟩

end MQResolvent

#print axioms MQResolvent.resolvent
