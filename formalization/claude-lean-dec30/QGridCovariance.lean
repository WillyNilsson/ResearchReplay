import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QGridCovariance

The grid covariance step from the mean bound on the grid (cost.tex, lines 612–662).

* `double_sum_identity`: the finite double-sum expansion
  `∑ᵢ∑ⱼ pᵢpⱼ(aᵢ-aⱼ)(bᵢ-bⱼ) = 2(P·∑p a b - (∑p a)(∑p b))`.
* `covariance_opposite`: the oppositely monotone covariance inequality.
  It is stated without dividing by `∑ p`.
* `grid_covariance`: the moment reduction
  `(∑ p w x)^2 (∑ p) ≤ (∑ p w)^2 (∑ p x^2)`.
* `boundary_weight_nonneg_decreasing` and `grid_covariance_boundary`: the concrete weight
  `max(R² - x², 0)`.
* `paired_factor_nonneg`, `paired_prod_nonneg` and `paired_product_nonneg`: the pairing
  `(j-a-1)(j-a) ≥ 0` on `ℤ`, and the consequence for finite products.
-/

namespace QGridCovariance

open Finset

/-- Double-sum expansion of the covariance. -/
theorem double_sum_identity {ι : Type*} (s : Finset ι) (p a b : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, p i * p j * (a i - a j) * (b i - b j)
      = 2 * ((∑ i ∈ s, p i) * (∑ i ∈ s, p i * a i * b i)
        - (∑ i ∈ s, p i * a i) * (∑ i ∈ s, p i * b i)) := by
  have h : ∀ i j, p i * p j * (a i - a j) * (b i - b j)
      = (p i * a i * b i) * p j + p i * (p j * a j * b j)
        - (p i * a i) * (p j * b j) - (p j * a j) * (p i * b i) := by
    intro i j; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- Covariance inequality for oppositely monotone functions.
It uses nonnegative weights and no division. -/
theorem covariance_opposite {ι : Type*} (s : Finset ι) (p w y : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hdec : ∀ i ∈ s, ∀ j ∈ s, y i ≤ y j → w j ≤ w i) :
    (∑ i ∈ s, p i) * (∑ i ∈ s, p i * w i * y i)
      ≤ (∑ i ∈ s, p i * w i) * (∑ i ∈ s, p i * y i) := by
  have h := double_sum_identity s p w y
  have hneg : ∑ i ∈ s, ∑ j ∈ s, p i * p j * (w i - w j) * (y i - y j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    apply Finset.sum_nonpos
    intro j hj
    have hpp := mul_nonneg (hp i hi) (hp j hj)
    have hprod : (w i - w j) * (y i - y j) ≤ 0 := by
      rcases le_total (y i) (y j) with hij | hij
      · have := hdec i hi j hj hij
        nlinarith
      · have := hdec j hj i hi hij
        nlinarith
    have heq : p i * p j * (w i - w j) * (y i - y j)
        = (p i * p j) * ((w i - w j) * (y i - y j)) := by ring
    rw [heq]
    nlinarith
  linarith

/-- Discrete Cauchy–Schwarz inequality, proved by the double sum. -/
theorem cauchy_double {ι : Type*} (s : Finset ι) (p y : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * y i) ^ 2 ≤ (∑ i ∈ s, p i) * (∑ i ∈ s, p i * y i * y i) := by
  have h := double_sum_identity s p y y
  have hpos : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * (y i - y j) * (y i - y j) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    have h1 := mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (mul_self_nonneg (y i - y j))
    linarith [h1, show p i * p j * (y i - y j) * (y i - y j)
      = p i * p j * ((y i - y j) * (y i - y j)) by ring]
  nlinarith

-- Scope: the grid covariance step (moment reduction) for a finite family with
-- nonnegative weights `p` and a nonnegative cutoff `w` that is nonincreasing in `|x|`.
theorem grid_covariance {ι : Type*} (s : Finset ι) (p w x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hdec : ∀ i ∈ s, ∀ j ∈ s, |x i| ≤ |x j| → w j ≤ w i) :
    (∑ i ∈ s, p i * w i * x i) ^ 2 * (∑ i ∈ s, p i)
      ≤ (∑ i ∈ s, p i * w i) ^ 2 * (∑ i ∈ s, p i * x i ^ 2) := by
  have hT : |∑ i ∈ s, p i * w i * x i| ≤ ∑ i ∈ s, p i * w i * |x i| := by
    calc |∑ i ∈ s, p i * w i * x i| ≤ ∑ i ∈ s, |p i * w i * x i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, p i * w i * |x i| := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [abs_mul, abs_mul, abs_of_nonneg (hp i hi), abs_of_nonneg (hw i hi)]
  have hA0 : 0 ≤ ∑ i ∈ s, p i * w i * |x i| :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (mul_nonneg (hp i hi) (hw i hi)) (abs_nonneg _))
  have hP : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg hp
  have hW : 0 ≤ ∑ i ∈ s, p i * w i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (hw i hi))
  have hM : 0 ≤ ∑ i ∈ s, p i * |x i| :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (abs_nonneg _))
  have hS : 0 ≤ ∑ i ∈ s, p i * x i ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
  have hcov : (∑ i ∈ s, p i) * (∑ i ∈ s, p i * w i * |x i|)
      ≤ (∑ i ∈ s, p i * w i) * (∑ i ∈ s, p i * |x i|) :=
    covariance_opposite s p w (fun i => |x i|) hp hdec
  have hcs0 : (∑ i ∈ s, p i * |x i|) ^ 2
      ≤ (∑ i ∈ s, p i) * (∑ i ∈ s, p i * |x i| * |x i|) :=
    cauchy_double s p (fun i => |x i|) hp
  have hsq : ∑ i ∈ s, p i * |x i| * |x i| = ∑ i ∈ s, p i * x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, abs_mul_abs_self]; ring
  have hcs : (∑ i ∈ s, p i * |x i|) ^ 2 ≤ (∑ i ∈ s, p i) * (∑ i ∈ s, p i * x i ^ 2) := by
    rw [hsq] at hcs0
    exact hcs0
  generalize ∑ i ∈ s, p i * w i * x i = T at hT ⊢
  generalize ∑ i ∈ s, p i * w i * |x i| = A at hT hA0 hcov
  generalize ∑ i ∈ s, p i = P at hP hcov hcs ⊢
  generalize ∑ i ∈ s, p i * w i = W at hW hcov ⊢
  generalize ∑ i ∈ s, p i * |x i| = M at hM hcov hcs
  generalize ∑ i ∈ s, p i * x i ^ 2 = S at hS hcs ⊢
  have hT2 : T ^ 2 ≤ A ^ 2 := by
    have := abs_nonneg T
    rw [← sq_abs]
    nlinarith
  have h1 : (P * A) ^ 2 ≤ (W * M) ^ 2 := by
    have := mul_nonneg hP hA0
    nlinarith
  have h2 : (W * M) ^ 2 ≤ W ^ 2 * (P * S) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg W)
  rcases eq_or_lt_of_le hP with h | h
  · rw [← h, mul_zero]
    exact mul_nonneg (sq_nonneg W) hS
  · have h3 : A ^ 2 * P ≤ W ^ 2 * S := by
      by_contra hc
      push_neg at hc
      have := mul_lt_mul_of_pos_left hc h
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hT2 hP]

/-- The optional boundary weight `max(R² - x², 0)` is nonnegative and nonincreasing in `|x|`. -/
theorem boundary_weight_nonneg_decreasing (R : ℝ) :
    (∀ t : ℝ, 0 ≤ max (R ^ 2 - t ^ 2) 0) ∧
    (∀ t u : ℝ, |t| ≤ |u| → max (R ^ 2 - u ^ 2) 0 ≤ max (R ^ 2 - t ^ 2) 0) := by
  refine ⟨fun t => le_max_right _ _, ?_⟩
  intro t u htu
  have h1 := sq_abs t
  have h2 := sq_abs u
  have ht0 := abs_nonneg t
  have hsq : t ^ 2 ≤ u ^ 2 := by nlinarith
  exact max_le_max (by linarith) le_rfl

/-- The grid covariance step for the concrete weight `max(R² - x², 0)`. -/
theorem grid_covariance_boundary {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (R : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * max (R ^ 2 - x i ^ 2) 0 * x i) ^ 2 * (∑ i ∈ s, p i)
      ≤ (∑ i ∈ s, p i * max (R ^ 2 - x i ^ 2) 0) ^ 2 * (∑ i ∈ s, p i * x i ^ 2) := by
  obtain ⟨hnn, hdec⟩ := boundary_weight_nonneg_decreasing R
  exact grid_covariance s p (fun i => max (R ^ 2 - x i ^ 2) 0) x hp
    (fun i _ => hnn (x i)) (fun i _ j _ h => hdec (x i) (x j) h)

/-- The paired factor `(j - a - 1)(j - a)` is nonnegative on `ℤ`. -/
theorem paired_factor_nonneg (j a : ℤ) : 0 ≤ (j - a - 1) * (j - a) := by
  rcases le_or_gt (j - a) 0 with h | h
  · nlinarith
  · have : 1 ≤ j - a := h
    nlinarith

/-- A finite product of paired factors is nonnegative. -/
theorem paired_prod_nonneg (s : Finset ℤ) (j : ℤ) :
    0 ≤ ∏ a ∈ s, ((j - a - 1) * (j - a)) :=
  Finset.prod_nonneg (fun a _ => paired_factor_nonneg j a)

/-- The paired product `f(j) f(j+1)` is nonnegative on `ℤ`.
Here `f(t) = c ∏ₐ (t - a - 1)`, and each root pair `a, a+1` comes from the factor
`j - a - 1`. -/
theorem paired_product_nonneg (s : Finset ℤ) (c j : ℤ) :
    0 ≤ (c * ∏ a ∈ s, (j - a - 1)) * (c * ∏ a ∈ s, ((j + 1) - a - 1)) := by
  have h : (c * ∏ a ∈ s, (j - a - 1)) * (c * ∏ a ∈ s, ((j + 1) - a - 1))
      = (c * c) * ∏ a ∈ s, ((j - a - 1) * (j - a)) := by
    rw [Finset.prod_mul_distrib]
    have : ∏ a ∈ s, ((j + 1) - a - 1) = ∏ a ∈ s, (j - a) :=
      Finset.prod_congr rfl (fun a _ => by ring)
    rw [this]; ring
  rw [h]
  exact mul_nonneg (mul_self_nonneg c) (paired_prod_nonneg s j)

end QGridCovariance

#print axioms QGridCovariance.double_sum_identity
#print axioms QGridCovariance.covariance_opposite
#print axioms QGridCovariance.grid_covariance
#print axioms QGridCovariance.boundary_weight_nonneg_decreasing
#print axioms QGridCovariance.grid_covariance_boundary
#print axioms QGridCovariance.paired_product_nonneg
