import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Linear-algebra core of the "connected fiber" argument: for a real symmetric
matrix `M` indexed by a finite type `I` with nonnegative off-diagonal entries,
whose graph of positive off-diagonal entries is connected, and a strictly
positive vector `f` with `M f = 0`, the quadratic form is negative
semidefinite with kernel spanned by `f`. The geometric input (that the
intersection matrix of a connected fiber has these properties) is not
formalized; it appears as hypotheses.
-/

namespace ConicPencil

open Finset

variable {I : Type*} [Fintype I]

/-- The quadratic form `xᵀ M x`. -/
def quadForm (M : I → I → ℝ) (x : I → ℝ) : ℝ := ∑ i, ∑ j, x i * M i j * x j

/-- The identity `-2 xᵀMx = ∑ᵢⱼ Mᵢⱼ fᵢ fⱼ (xᵢ/fᵢ - xⱼ/fⱼ)²`. -/
theorem neg_two_mul_quadForm (M : I → I → ℝ) (f x : I → ℝ)
    (hsym : ∀ i j, M i j = M j i) (hf : ∀ i, 0 < f i)
    (hMf : ∀ i, ∑ j, M i j * f j = 0) :
    -2 * quadForm M x = ∑ i, ∑ j, M i j * f i * f j * (x i / f i - x j / f j) ^ 2 := by
  have key : ∀ i j, M i j * f i * f j * (x i / f i - x j / f j) ^ 2
      = (x i / f i) ^ 2 * f i * (M i j * f j) + (x j / f j) ^ 2 * f j * (M i j * f i)
        - 2 * (x i * M i j * x j) := by
    intro i j
    have hxi : x i = f i * (x i / f i) := by
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self (hf i).ne', mul_one]
    have hxj : x j = f j * (x j / f j) := by
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self (hf j).ne', mul_one]
    calc M i j * f i * f j * (x i / f i - x j / f j) ^ 2
        = (x i / f i) ^ 2 * f i * (M i j * f j) + (x j / f j) ^ 2 * f j * (M i j * f i)
          - 2 * ((f i * (x i / f i)) * M i j * (f j * (x j / f j))) := by ring
      _ = _ := by rw [← hxi, ← hxj]
  have h1 : ∑ i, ∑ j, (x i / f i) ^ 2 * f i * (M i j * f j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum, hMf i, mul_zero]
  have h2 : ∑ i, ∑ j, (x j / f j) ^ 2 * f j * (M i j * f i) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hc : ∑ i, M i j * f i = 0 := by
      rw [← hMf j]
      exact Finset.sum_congr rfl (fun i _ => by rw [hsym i j])
    rw [← Finset.mul_sum, hc, mul_zero]
  have hQ : ∑ i, ∑ j, 2 * (x i * M i j * x j) = 2 * quadForm M x := by
    unfold quadForm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => key i j))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, hQ]
  ring

theorem term_nonneg (M : I → I → ℝ) (f x : I → ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j) (hf : ∀ i, 0 < f i) (i j : I) :
    0 ≤ M i j * f i * f j * (x i / f i - x j / f j) ^ 2 := by
  by_cases h : i = j
  · subst h
    simp
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hoff i j h) (le_of_lt (hf i)))
      (le_of_lt (hf j))) (sq_nonneg _)

/-- Negative semidefiniteness: `xᵀ M x ≤ 0`. -/
theorem quadForm_nonpos (M : I → I → ℝ) (f x : I → ℝ)
    (hsym : ∀ i j, M i j = M j i) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hf : ∀ i, 0 < f i) (hMf : ∀ i, ∑ j, M i j * f j = 0) :
    quadForm M x ≤ 0 := by
  have hid := neg_two_mul_quadForm M f x hsym hf hMf
  have hnn : 0 ≤ ∑ i, ∑ j, M i j * f i * f j * (x i / f i - x j / f j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => term_nonneg M f x hoff hf i j))
  linarith

/-- Equality case: `xᵀ M x = 0` iff `x` is proportional to `f`
(connectivity of the graph of positive off-diagonal entries is used). -/
theorem quadForm_eq_zero_iff (M : I → I → ℝ) (f x : I → ℝ)
    (hsym : ∀ i j, M i j = M j i) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hf : ∀ i, 0 < f i) (hMf : ∀ i, ∑ j, M i j * f j = 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < M a b) i j) :
    quadForm M x = 0 ↔ ∃ c : ℝ, ∀ i, x i = c * f i := by
  have hid := neg_two_mul_quadForm M f x hsym hf hMf
  constructor
  · intro hQ
    have hsum : ∑ i, ∑ j, M i j * f i * f j * (x i / f i - x j / f j) ^ 2 = 0 := by
      rw [← hid, hQ, mul_zero]
    have hT : ∀ i j, M i j * f i * f j * (x i / f i - x j / f j) ^ 2 = 0 := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
        (fun j _ => term_nonneg M f x hoff hf i j))).mp hsum i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => term_nonneg M f x hoff hf i j)).mp hi j (Finset.mem_univ j)
    have hstep : ∀ a b, (a ≠ b ∧ 0 < M a b) → x b / f b = x a / f a := by
      intro a b hab
      have h0 := hT a b
      have hpos : 0 < M a b * f a * f b := mul_pos (mul_pos hab.2 (hf a)) (hf b)
      have hsq : (x a / f a - x b / f b) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hpos.ne'
        · exact h
      have := (pow_eq_zero_iff two_ne_zero).mp hsq
      linarith
    by_cases hI : Nonempty I
    · obtain ⟨i0⟩ := hI
      refine ⟨x i0 / f i0, fun j => ?_⟩
      have hj : x j / f j = x i0 / f i0 := by
        have hr := hconn i0 j
        induction hr with
        | refl => rfl
        | tail _ hbc ih => rw [hstep _ _ hbc, ih]
      rw [← hj, div_mul_eq_mul_div, mul_div_assoc, div_self (hf j).ne', mul_one]
    · exact ⟨0, fun i => absurd ⟨i⟩ hI⟩
  · rintro ⟨c, hc⟩
    have h0 : ∑ i, ∑ j, M i j * f i * f j * (x i / f i - x j / f j) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by
        rw [hc i, hc j, mul_div_assoc, div_self (hf i).ne', mul_div_assoc,
          div_self (hf j).ne']
        ring))
    rw [h0] at hid
    linarith

/-- Scope: deduction for a (degree-zero, vertical) vector `x` whose pairing with
every component vanishes, i.e. `(M x)ᵢ = 0` for all `i`: `x` is proportional to
`f`, hence either has full support or is zero. -/
theorem kernel_full_support_or_zero (M : I → I → ℝ) (f x : I → ℝ)
    (hsym : ∀ i j, M i j = M j i) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hf : ∀ i, 0 < f i) (hMf : ∀ i, ∑ j, M i j * f j = 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < M a b) i j)
    (hx : ∀ i, ∑ j, M i j * x j = 0) :
    (∃ c : ℝ, ∀ i, x i = c * f i) ∧ ((∀ i, x i ≠ 0) ∨ ∀ i, x i = 0) := by
  have hQ : quadForm M x = 0 := by
    unfold quadForm
    apply Finset.sum_eq_zero
    intro i _
    rw [show ∑ j, x i * M i j * x j = x i * ∑ j, M i j * x j by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring), hx i, mul_zero]
  obtain ⟨c, hc⟩ := (quadForm_eq_zero_iff M f x hsym hoff hf hMf hconn).mp hQ
  refine ⟨⟨c, hc⟩, ?_⟩
  by_cases h0 : c = 0
  · right
    intro i
    rw [hc i, h0, zero_mul]
  · left
    intro i
    rw [hc i]
    exact mul_ne_zero h0 (hf i).ne'

end ConicPencil

#print axioms ConicPencil.neg_two_mul_quadForm
#print axioms ConicPencil.quadForm_nonpos
#print axioms ConicPencil.quadForm_eq_zero_iff
#print axioms ConicPencil.kernel_full_support_or_zero
