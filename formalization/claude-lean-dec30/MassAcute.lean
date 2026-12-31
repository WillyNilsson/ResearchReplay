import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MassAcute

/-
Numerical inductive step of Proposition `linear` in the excerpt.

Notation: `m i` is the mass `|Z(C_i)| ≥ 0` of the `i`-th stable cone factor,
`h i` is `h(G, C_i)`, and `M = |Z(F)|`.

* In the branch `R/c ≤ x i`, the hypothesis `hbig` is the induction hypothesis.
  It may only be used for children of strictly smaller mass.
* In the branch `x i < R/c`, the hypothesis `hsmall` packages the background inputs
  (Proposition `boundedpair` and estimate `small`) as explicit hypotheses.

Conclusion:
1. Strict child decrease: every factor in the large branch satisfies
   `m i ≤ x i - c y i / 2` and `m i < M`.
2. The bound `H + ∑ h i ≤ D * M`.
-/
theorem inductive_step {ι : Type*} [Fintype ι]
    (c r0 R δ H H' D M : ℝ) (x y m h : ι → ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hr0 : 0 < r0) (hr0R : r0 ≤ R) (hδ : 0 < δ)
    (hH : 0 ≤ H) (hH' : 0 ≤ H') (hD : 0 ≤ D)
    (h2H : 2 * H ≤ D * c * r0) (hHH : H + H' ≤ D * δ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hM : ∑ i, x i = M) (hylo : r0 ≤ ∑ i, y i) (hyhi : ∑ i, y i ≤ R)
    (hm0 : ∀ i, 0 ≤ m i)
    (hm : ∀ i, m i ^ 2 ≤ x i ^ 2 + y i ^ 2 - 2 * c * x i * y i)
    (hsmall : ∀ i, x i < R / c → δ ≤ x i ∧ h i ≤ H')
    (hbig : ∀ i, R / c ≤ x i → m i < M → h i ≤ D * m i) :
    (∀ i, R / c ≤ x i → m i ≤ x i - c * y i / 2 ∧ m i < M) ∧
      H + ∑ i, h i ≤ D * M := by
  classical
  have hyle : ∀ i, y i ≤ ∑ j, y j := fun i =>
    Finset.single_le_sum (f := y) (fun j _ => (hy j).le) (Finset.mem_univ i)
  have hxle : ∀ i, x i ≤ M := by
    intro i
    have : x i ≤ ∑ j, x j :=
      Finset.single_le_sum (f := x) (fun j _ => (hx j).le) (Finset.mem_univ i)
    linarith
  have child : ∀ i, R / c ≤ x i → m i ≤ x i - c * y i / 2 ∧ m i < M := by
    intro i hi
    have hRc : R ≤ x i * c := (div_le_iff₀ hc0).mp hi
    have hcx : R ≤ c * x i := by nlinarith
    have hyc : y i ≤ c * x i := by linarith [hyle i]
    have hcy : c * y i ≤ y i := by nlinarith [hy i]
    have hcxx : c * x i ≤ x i := by nlinarith [hx i]
    have ht0 : 0 ≤ x i - c * y i / 2 := by nlinarith [hy i, hc0]
    have hyy : y i * y i ≤ c * x i * y i := mul_le_mul_of_nonneg_right hyc (hy i).le
    have hsq : m i ^ 2 ≤ (x i - c * y i / 2) ^ 2 := by
      nlinarith [hyy, sq_nonneg (c * y i), hm i]
    have hmt : m i ≤ x i - c * y i / 2 := by
      by_contra hcon0
      have hcon := not_le.mp hcon0
      nlinarith [mul_pos (sub_pos.mpr hcon) (by linarith [hm0 i] : 0 < m i + (x i - c * y i / 2))]
    refine ⟨hmt, ?_⟩
    have : 0 < c * y i := mul_pos hc0 (hy i)
    linarith [hxle i]
  have hb1 : ∀ i, R / c ≤ x i → h i ≤ D * x i - D * c * y i / 2 := by
    intro i hi
    have h1 := hbig i hi (child i hi).2
    have h2 := mul_le_mul_of_nonneg_left (child i hi).1 hD
    have e : D * (x i - c * y i / 2) = D * x i - D * c * y i / 2 := by ring
    linarith
  have hle : ∀ i, h i ≤ D * x i := by
    intro i
    by_cases hi : R / c ≤ x i
    · have h1 := hb1 i hi
      have h2 : 0 ≤ D * c * y i := mul_nonneg (mul_nonneg hD hc0.le) (hy i).le
      linarith
    · have hi' := not_le.mp hi
      obtain ⟨h1, h2⟩ := hsmall i hi'
      have := mul_le_mul_of_nonneg_left h1 hD
      linarith
  refine ⟨child, ?_⟩
  by_cases hall : ∀ i, R / c ≤ x i
  · have s : ∑ i, h i ≤ ∑ i, (D * x i - D * c / 2 * y i) :=
      Finset.sum_le_sum (fun i _ => by have := hb1 i (hall i); linarith)
    have e : ∑ i, (D * x i - D * c / 2 * y i) = D * M - D * c / 2 * ∑ i, y i := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM]
    have hdc : 0 ≤ D * c / 2 := by
      have := mul_nonneg hD hc0.le
      linarith
    have := mul_le_mul_of_nonneg_left hylo hdc
    linarith
  · obtain ⟨i0, hi0'⟩ := not_forall.mp hall
    have hi0 := not_le.mp hi0'
    obtain ⟨h1, h2⟩ := hsmall i0 hi0
    have h3 := mul_le_mul_of_nonneg_left h1 hD
    have e1 : h i0 + ∑ i ∈ Finset.univ.erase i0, h i = ∑ i, h i :=
      Finset.add_sum_erase _ _ (Finset.mem_univ i0)
    have e2 : D * x i0 + ∑ i ∈ Finset.univ.erase i0, D * x i = ∑ i, D * x i :=
      Finset.add_sum_erase _ _ (Finset.mem_univ i0)
    have e3 : ∑ i, D * x i = D * M := by rw [← Finset.mul_sum, hM]
    have s1 : ∑ i ∈ Finset.univ.erase i0, h i ≤ ∑ i ∈ Finset.univ.erase i0, D * x i :=
      Finset.sum_le_sum (fun i _ => hle i)
    linarith

end MassAcute

-- Scope: full numerical inductive step (strict child decrease and H + ∑ h_i ≤ D*M).
#print axioms MassAcute.inductive_step
