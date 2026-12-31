import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Module: MQDilation
-- Disjoint-support factorization of a finite real array T, following the
-- source proof.
-- Hypotheses: positive balancing weights a, b with M b ≤ a and Mᵀ a ≤ b,
-- where M = (|T i j|).
-- We construct U, V with U i j * V i j = T i j, column sums ∑ i U i j² ≤ 1
-- and row sums ∑ j V i j² ≤ 1. Then we add explicit spare weights on two
-- disjoint sets of spare coordinates, so that these sums become equalities.
-- From this we deduce the two finite l2 isometry formulas and the pairing
-- formula ⟨Vy, Ux⟩ = ∑ y_i T_ij x_j for arbitrary x, y.
-- The common coordinate space is (Fin m × Fin n) ⊕ (Fin n ⊕ Fin m).

namespace MQDilation

variable {m n : ℕ}

/-- Phase of a real number, with phase one at zero. -/
noncomputable def sg (t : ℝ) : ℝ := if t < 0 then -1 else 1

lemma sg_sq (t : ℝ) : sg t ^ 2 = 1 := by
  unfold sg
  split_ifs <;> norm_num

lemma sg_abs (t : ℝ) : sg t * |t| = t := by
  unfold sg
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

/-- Image of x under U, on the common coordinate space. -/
def Uvec (U : Fin m → Fin n → ℝ) (sU : Fin n → ℝ) (x : Fin n → ℝ) :
    (Fin m × Fin n) ⊕ (Fin n ⊕ Fin m) → ℝ
  | Sum.inl p => U p.1 p.2 * x p.2
  | Sum.inr (Sum.inl j) => sU j * x j
  | Sum.inr (Sum.inr _) => 0

/-- Image of y under V, on the common coordinate space. -/
def Vvec (V : Fin m → Fin n → ℝ) (sV : Fin m → ℝ) (y : Fin m → ℝ) :
    (Fin m × Fin n) ⊕ (Fin n ⊕ Fin m) → ℝ
  | Sum.inl p => V p.1 p.2 * y p.1
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr i) => sV i * y i

lemma iso_U (U : Fin m → Fin n → ℝ) (sU : Fin n → ℝ)
    (h : ∀ j, ∑ i, U i j ^ 2 + sU j ^ 2 = 1) (x : Fin n → ℝ) :
    ∑ k, (Uvec U sU x k) ^ 2 = ∑ j, x j ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Uvec, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj : ∑ i, (U i j * x j) ^ 2 = (∑ i, U i j ^ 2) * x j ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hj]
  linear_combination (x j ^ 2) * h j

lemma iso_V (V : Fin m → Fin n → ℝ) (sV : Fin m → ℝ)
    (h : ∀ i, ∑ j, V i j ^ 2 + sV i ^ 2 = 1) (y : Fin m → ℝ) :
    ∑ k, (Vvec V sV y k) ^ 2 = ∑ i, y i ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Vvec, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi : ∑ j, (V i j * y i) ^ 2 = (∑ j, V i j ^ 2) * y i ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hi]
  linear_combination (y i ^ 2) * h i

lemma pairing (T U V : Fin m → Fin n → ℝ) (sU : Fin n → ℝ) (sV : Fin m → ℝ)
    (hT : ∀ i j, U i j * V i j = T i j) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    ∑ k, Vvec V sV y k * Uvec U sU x k = ∑ i, ∑ j, y i * T i j * x j := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Uvec, Vvec, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← hT i j]
  ring

noncomputable def Ufac (T : Fin m → Fin n → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (i : Fin m) (j : Fin n) : ℝ :=
  sg (T i j) * Real.sqrt (|T i j| * a i / b j)

noncomputable def Vfac (T : Fin m → Fin n → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (i : Fin m) (j : Fin n) : ℝ :=
  Real.sqrt (|T i j| * b j / a i)

-- Main theorem: disjoint-support factorization with explicit spare weights,
-- the two finite l2 isometry formulas, and the pairing formula.
theorem factorization (T : Fin m → Fin n → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (h1 : ∀ i, ∑ j, |T i j| * b j ≤ a i)
    (h2 : ∀ j, ∑ i, |T i j| * a i ≤ b j) :
    ∃ (U V : Fin m → Fin n → ℝ) (sU : Fin n → ℝ) (sV : Fin m → ℝ),
      (∀ i j, U i j * V i j = T i j) ∧
      (∀ j, ∑ i, U i j ^ 2 ≤ 1) ∧
      (∀ i, ∑ j, V i j ^ 2 ≤ 1) ∧
      (∀ j, ∑ i, U i j ^ 2 + sU j ^ 2 = 1) ∧
      (∀ i, ∑ j, V i j ^ 2 + sV i ^ 2 = 1) ∧
      (∀ x : Fin n → ℝ, ∑ k, (Uvec U sU x k) ^ 2 = ∑ j, x j ^ 2) ∧
      (∀ y : Fin m → ℝ, ∑ k, (Vvec V sV y k) ^ 2 = ∑ i, y i ^ 2) ∧
      (∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
        ∑ k, Vvec V sV y k * Uvec U sU x k = ∑ i, ∑ j, y i * T i j * x j) := by
  have hUsq : ∀ i j, Ufac T a b i j ^ 2 = |T i j| * a i / b j := by
    intro i j
    simp only [Ufac]
    rw [mul_pow, sg_sq, one_mul, Real.sq_sqrt]
    exact div_nonneg (mul_nonneg (abs_nonneg _) (ha i).le) (hb j).le
  have hVsq : ∀ i j, Vfac T a b i j ^ 2 = |T i j| * b j / a i := by
    intro i j
    simp only [Vfac]
    rw [Real.sq_sqrt]
    exact div_nonneg (mul_nonneg (abs_nonneg _) (hb j).le) (ha i).le
  have hcol : ∀ j, ∑ i, Ufac T a b i j ^ 2 ≤ 1 := by
    intro j
    have hs : ∑ i, |T i j| * a i / b j = (∑ i, |T i j| * a i) * (b j)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => div_eq_mul_inv _ _)
    rw [Finset.sum_congr rfl (fun i _ => hUsq i j), hs, ← div_eq_mul_inv,
      div_le_one (hb j)]
    exact h2 j
  have hrow : ∀ i, ∑ j, Vfac T a b i j ^ 2 ≤ 1 := by
    intro i
    have hs : ∑ j, |T i j| * b j / a i = (∑ j, |T i j| * b j) * (a i)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => div_eq_mul_inv _ _)
    rw [Finset.sum_congr rfl (fun j _ => hVsq i j), hs, ← div_eq_mul_inv,
      div_le_one (ha i)]
    exact h1 i
  have hprod : ∀ i j, Ufac T a b i j * Vfac T a b i j = T i j := by
    intro i j
    simp only [Ufac, Vfac]
    rw [mul_assoc, ← Real.sqrt_mul
      (div_nonneg (mul_nonneg (abs_nonneg _) (ha i).le) (hb j).le)]
    have hkey : |T i j| * a i / b j * (|T i j| * b j / a i) = |T i j| * |T i j| := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (hb j).ne' (ha i).ne')]
      ring
    rw [hkey, Real.sqrt_mul_self (abs_nonneg _), sg_abs]
  have hspU : ∀ j, ∑ i, Ufac T a b i j ^ 2
      + (Real.sqrt (1 - ∑ i, Ufac T a b i j ^ 2)) ^ 2 = 1 := by
    intro j
    rw [Real.sq_sqrt (sub_nonneg.mpr (hcol j))]
    ring
  have hspV : ∀ i, ∑ j, Vfac T a b i j ^ 2
      + (Real.sqrt (1 - ∑ j, Vfac T a b i j ^ 2)) ^ 2 = 1 := by
    intro i
    rw [Real.sq_sqrt (sub_nonneg.mpr (hrow i))]
    ring
  refine ⟨Ufac T a b, Vfac T a b,
    fun j => Real.sqrt (1 - ∑ i, Ufac T a b i j ^ 2),
    fun i => Real.sqrt (1 - ∑ j, Vfac T a b i j ^ 2),
    hprod, hcol, hrow, hspU, hspV, ?_, ?_, ?_⟩
  · intro x
    exact iso_U _ _ hspU x
  · intro y
    exact iso_V _ _ hspV y
  · intro x y
    exact pairing T _ _ _ _ hprod x y

end MQDilation

#print axioms MQDilation.factorization
