import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TreeTerminal

open Finset

/-- The quadratic form `v ↦ vᵀ E v` of a real `n × n` matrix. -/
def qform {n : ℕ} (E : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * E i j * v j

/-- Scope: if all entries of `E` have absolute value at most one, then
`vᵀ E v ≤ n * ‖v‖²` for every real vector `v`, for arbitrary `n`.
Proved by the finite double sum with `2|v_i v_j| ≤ v_i² + v_j²`. -/
theorem qform_le_of_abs_le_one {n : ℕ} (E : Fin n → Fin n → ℝ)
    (hE : ∀ i j, |E i j| ≤ 1) (v : Fin n → ℝ) :
    qform E v ≤ (n : ℝ) * ∑ i, v i ^ 2 := by
  have key : ∀ i j, v i * E i j * v j ≤ (v i ^ 2 + v j ^ 2) / 2 := by
    intro i j
    have h1 : v i * E i j * v j ≤ |v i * E i j * v j| := le_abs_self _
    have h2 : |v i * E i j * v j| = |v i| * |E i j| * |v j| := by
      rw [abs_mul, abs_mul]
    have h3 : |v i| * |E i j| * |v j| ≤ |v i| * |v j| := by
      have a := mul_le_mul_of_nonneg_left (hE i j) (abs_nonneg (v i))
      have b := mul_le_mul_of_nonneg_right a (abs_nonneg (v j))
      linarith
    have h4 : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      have s := sq_nonneg (|v i| - |v j|)
      have e1 : |v i| ^ 2 = v i ^ 2 := sq_abs _
      have e2 : |v j| ^ 2 = v j ^ 2 := sq_abs _
      nlinarith
    linarith
  have hhalf : ∑ j : Fin n, v j ^ 2 / 2 = (∑ j, v j ^ 2) * (1 / 2) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold qform
  calc ∑ i, ∑ j, v i * E i j * v j
      ≤ ∑ i : Fin n, ∑ j : Fin n, (v i ^ 2 + v j ^ 2) / 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => key i j))
    _ = ∑ i : Fin n, ((n : ℝ) * (v i ^ 2 / 2) + ∑ j : Fin n, v j ^ 2 / 2) := by
        apply Finset.sum_congr rfl
        intro i _
        simp_rw [add_div]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) * ∑ i, v i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hhalf]
        ring

/-- Scope (abstract form of the leaf lemma's quadratic estimate).
Hypothesis `hfac` is the rooted factorization
`vᵀE⁺v = (uᵀv)² − Σ_i c_i (u_i v_i)² − Σ_e d_e (Σ_i w_{e,i} v_i)²`,
where the first sum collects the terminal edges (one per leaf `i`) and the
second the remaining edges (arbitrary index type, coefficients `d_e ≥ 0`,
arbitrary linear forms `w_e`). The terminal coefficients satisfy
`c_i u_i² ≥ L`. The derivation of this factorization from the tree
(telescoping along root paths) is taken as a hypothesis. `E⁻` has entries
of absolute value `≤ 1`. If `L > n`, the average `(vᵀE⁺v + vᵀE⁻v)/2` is
strictly negative for every nonzero `v` with `uᵀv = 0`. -/
theorem average_neg_on_perp {n : ℕ} (u : Fin n → ℝ) (Ep Em : Fin n → Fin n → ℝ)
    {ι : Type} [Fintype ι] (d : ι → ℝ) (w : ι → Fin n → ℝ) (c : Fin n → ℝ) (L : ℝ)
    (hfac : ∀ v : Fin n → ℝ, qform Ep v =
      (∑ i, u i * v i) ^ 2 - ∑ i, c i * (u i * v i) ^ 2
        - ∑ e, d e * (∑ i, w e i * v i) ^ 2)
    (hc : ∀ i, L ≤ c i * u i ^ 2) (hd : ∀ e, 0 ≤ d e)
    (hEm : ∀ i j, |Em i j| ≤ 1) (hL : (n : ℝ) < L)
    (v : Fin n → ℝ) (hv : ∑ i, u i * v i = 0) (hne : v ≠ 0) :
    (qform Ep v + qform Em v) / 2 < 0 := by
  have hT : L * ∑ i, v i ^ 2 ≤ ∑ i, c i * (u i * v i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have a := mul_le_mul_of_nonneg_right (hc i) (sq_nonneg (v i))
    have e : c i * (u i * v i) ^ 2 = c i * u i ^ 2 * v i ^ 2 := by ring
    rw [e]
    exact a
  have hR : 0 ≤ ∑ e, d e * (∑ i, w e i * v i) ^ 2 :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (hd e) (sq_nonneg _))
  have h0 : (∑ i, u i * v i) ^ 2 = 0 := by rw [hv]; ring
  have hP := hfac v
  have hM := qform_le_of_abs_le_one Em hEm v
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hvi : 0 < v i ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
  have hS1 : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hS : 0 < ∑ j, v j ^ 2 := lt_of_lt_of_le hvi hS1
  have hm := mul_lt_mul_of_pos_right hL hS
  linarith

#print axioms TreeTerminal.qform_le_of_abs_le_one
#print axioms TreeTerminal.average_neg_on_perp

end TreeTerminal
