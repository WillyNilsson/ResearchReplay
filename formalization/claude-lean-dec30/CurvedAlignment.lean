import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CurvedAlignment

The finite scalar heart of the return lemma (Lemma `return` in curved.tex).

Indices `i ∈ ι`, `j ∈ κ` are finite.
* `u i j ≥ 0` plays the role of `|t_ij| b_i`.
* `a j ≥ 0` are the coefficients of the unit tuple.
* `c j = ∑ i, u i j` and `e j = ∑ i, u i j * D i j`.
* `D i j ∈ [0,2]` plays the role of `‖y_i - θ_ij x_j‖`.
* `f i j ≤ 1` plays the role of `Re j(y_i)(θ_ij x_j)`, with `f i j ≤ 1 - 2δ`
  whenever `D i j ≥ η`. This is the uniform convexity input, which is taken
  here as a hypothesis.

From the near-extremality `∑ a_j u_ij f_ij ≥ 1 - ε` we derive the four
quantitative bounds that are used in the paper's proof.
-/

namespace CurvedAlignment

/-- Scope: purely finite scalar inequalities, with no limits. Under the
stated hypotheses we obtain
(1) `∑ a_j u_ij ≤ 1`,
(2) `∑ (c_j - a_j)^2 ≤ 2ε`,
(3) `∑ a_j u_ij D_ij ≤ η + ε/δ`,
(4) `∑ e_j^2 ≤ 4 √(2ε) + 2(η + ε/δ)`. -/
theorem return_scalar {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u D f : ι → κ → ℝ) (a c e : κ → ℝ) (δ η ε : ℝ)
    (hu : ∀ i j, 0 ≤ u i j) (ha : ∀ j, 0 ≤ a j)
    (hc : ∀ j, c j = ∑ i, u i j) (he : ∀ j, e j = ∑ i, u i j * D i j)
    (hD0 : ∀ i j, 0 ≤ D i j) (hD2 : ∀ i j, D i j ≤ 2)
    (ha2 : ∑ j, a j ^ 2 = 1) (hc2 : ∑ j, c j ^ 2 ≤ 1)
    (hf1 : ∀ i j, f i j ≤ 1) (hfη : ∀ i j, η ≤ D i j → f i j ≤ 1 - 2 * δ)
    (hδ : 0 < δ) (hη : 0 < η) (hε : 0 ≤ ε)
    (hmain : 1 - ε ≤ ∑ i, ∑ j, a j * u i j * f i j) :
    (∑ i, ∑ j, a j * u i j ≤ 1) ∧
    (∑ j, (c j - a j) ^ 2 ≤ 2 * ε) ∧
    (∑ i, ∑ j, a j * u i j * D i j ≤ η + ε / δ) ∧
    (∑ j, e j ^ 2 ≤ 4 * Real.sqrt (2 * ε) + 2 * (η + ε / δ)) := by
  have hac : ∑ i, ∑ j, a j * u i j = ∑ j, a j * c j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hc, Finset.mul_sum]
  have hacle : ∑ j, a j * c j ≤ 1 := by
    have hp : ∀ j, 2 * (a j * c j) ≤ a j ^ 2 + c j ^ 2 := fun j => by
      nlinarith [sq_nonneg (a j - c j)]
    have h2 : ∑ j, 2 * (a j * c j) ≤ ∑ j, (a j ^ 2 + c j ^ 2) :=
      Finset.sum_le_sum (fun j _ => hp j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
    linarith
  have hf : ∑ i, ∑ j, a j * u i j * f i j ≤ ∑ i, ∑ j, a j * u i j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_of_le_one_right (mul_nonneg (ha j) (hu i j)) (hf1 i j)
  have hacge : 1 - ε ≤ ∑ j, a j * c j := by linarith
  -- part 1
  have P1 : ∑ i, ∑ j, a j * u i j ≤ 1 := by linarith
  -- part 2
  have P2 : ∑ j, (c j - a j) ^ 2 ≤ 2 * ε := by
    have hexp : ∑ j, (c j - a j) ^ 2
        = ∑ j, c j ^ 2 - 2 * ∑ j, a j * c j + ∑ j, a j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  -- part 3
  have hpt : ∀ i j, a j * u i j * D i j ≤
      η * (a j * u i j) + δ⁻¹ * (a j * u i j - a j * u i j * f i j) := by
    intro i j
    have hw : 0 ≤ a j * u i j := mul_nonneg (ha j) (hu i j)
    have hwf : a j * u i j * f i j ≤ a j * u i j :=
      mul_le_of_le_one_right hw (hf1 i j)
    by_cases h : η ≤ D i j
    · have h1 : a j * u i j * D i j ≤ a j * u i j * 2 :=
        mul_le_mul_of_nonneg_left (hD2 i j) hw
      have h2 : a j * u i j * f i j ≤ a j * u i j * (1 - 2 * δ) :=
        mul_le_mul_of_nonneg_left (hfη i j h) hw
      have h3 : a j * u i j * 2 ≤ δ⁻¹ * (a j * u i j - a j * u i j * f i j) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hδ]
        nlinarith
      have h4 : 0 ≤ η * (a j * u i j) := mul_nonneg hη.le hw
      linarith
    · push_neg at h
      have h1 : a j * u i j * D i j ≤ a j * u i j * η :=
        mul_le_mul_of_nonneg_left h.le hw
      have h3 : 0 ≤ δ⁻¹ * (a j * u i j - a j * u i j * f i j) :=
        mul_nonneg (inv_nonneg.2 hδ.le) (by linarith)
      nlinarith
  have h3sum : ∑ i, ∑ j, a j * u i j * D i j ≤
      ∑ i, ∑ j, (η * (a j * u i j) + δ⁻¹ * (a j * u i j - a j * u i j * f i j)) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))
  have heq : ∑ i, ∑ j, (η * (a j * u i j) + δ⁻¹ * (a j * u i j - a j * u i j * f i j))
      = η * (∑ i, ∑ j, a j * u i j)
        + δ⁻¹ * ((∑ i, ∑ j, a j * u i j) - ∑ i, ∑ j, a j * u i j * f i j) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have P3 : ∑ i, ∑ j, a j * u i j * D i j ≤ η + ε / δ := by
    rw [heq] at h3sum
    have hA : η * (∑ i, ∑ j, a j * u i j) ≤ η := by nlinarith
    have hB : δ⁻¹ * ((∑ i, ∑ j, a j * u i j) - ∑ i, ∑ j, a j * u i j * f i j)
        ≤ ε / δ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hδ.le)
    linarith
  -- part 4
  have he0 : ∀ j, 0 ≤ e j := fun j => by
    rw [he]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hu i j) (hD0 i j))
  have he2 : ∀ j, e j ≤ 2 * c j := fun j => by
    rw [he, hc, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [hu i j, hD2 i j])
  have hae : ∑ j, a j * e j = ∑ i, ∑ j, a j * u i j * D i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hs1 : ∑ j, e j ^ 2 ≤ 2 * ∑ j, c j * e j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => by nlinarith [he0 j, he2 j])
  have hs2 : ∑ j, e j ^ 2 ≤ 4 := by
    have h : ∑ j, e j ^ 2 ≤ ∑ j, 4 * c j ^ 2 :=
      Finset.sum_le_sum (fun j _ => by
        nlinarith [mul_nonneg (sub_nonneg.2 (he2 j)) (he0 j),
          sq_nonneg (2 * c j - e j)])
    rw [← Finset.mul_sum] at h
    linarith
  have hsplit : ∑ j, c j * e j = ∑ j, (c j - a j) * e j + ∑ j, a j * e j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hcs : (∑ j, (c j - a j) * e j) ^ 2 ≤
      (∑ j, (c j - a j) ^ 2) * ∑ j, e j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hP0 : 0 ≤ ∑ j, (c j - a j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hQ0 : 0 ≤ ∑ j, e j ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hprod : (∑ j, (c j - a j) ^ 2) * ∑ j, e j ^ 2 ≤ (2 * ε) * 4 :=
    mul_le_mul P2 hs2 hQ0 (by linarith)
  have hX : ∑ j, (c j - a j) * e j ≤ 2 * Real.sqrt (2 * ε) := by
    by_contra hcon
    push_neg at hcon
    have hs := Real.sqrt_nonneg (2 * ε)
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 * ε by linarith)
    nlinarith [mul_lt_mul'' hcon hcon (by linarith) (by linarith)]
  have P4 : ∑ j, e j ^ 2 ≤ 4 * Real.sqrt (2 * ε) + 2 * (η + ε / δ) := by
    linarith
  exact ⟨P1, P2, P3, P4⟩

end CurvedAlignment

-- Principal theorem: finite scalar bounds (1)–(4) of the return lemma.
#print axioms CurvedAlignment.return_scalar
