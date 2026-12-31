import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SchreierEntropy

/-- Core real-log step: for `a, c > 0`, `2a² - 2ac ≤ a² log(a²/c²)`.
This is `-log t ≥ 2(1 - √t)` with `t = c²/a²`, from `log u ≤ u - 1`. -/
lemma log_bound_aux {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    2 * a ^ 2 - 2 * (a * c) ≤ a ^ 2 * Real.log (a ^ 2 / c ^ 2) := by
  have ha' : a ≠ 0 := ne_of_gt ha
  have h1 : Real.log (c / a) ≤ c / a - 1 := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div (ne_of_gt hc) ha'] at h1
  rw [Real.log_div (pow_ne_zero 2 ha') (pow_ne_zero 2 (ne_of_gt hc)),
    Real.log_pow, Real.log_pow]
  have h2 : a ^ 2 * (c / a) = a * c := by
    rw [div_eq_mul_inv]
    have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha'
    calc a ^ 2 * (c * a⁻¹) = (a * a⁻¹) * (a * c) := by ring
      _ = a * c := by rw [hinv, one_mul]
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  push_cast
  nlinarith [h2, h3]

/-- Termwise bound: `2x - 2√x√y ≤ x log(x/y)` for `x, y > 0`. -/
lemma term_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * x - 2 * (Real.sqrt x * Real.sqrt y) ≤ x * Real.log (x / y) := by
  have := log_bound_aux (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)
  rwa [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] at this

variable {ι : Type*}

/-- The defect `∑ h log(h/b)`. Since Lean's `Real.log 0 = 0`, terms with `h i = 0`
contribute exactly zero, matching the convention of the manuscript. -/
noncomputable def defect (s : Finset ι) (h b : ι → ℝ) : ℝ :=
  ∑ i ∈ s, h i * Real.log (h i / b i)

/-- Scope: `h` a probability vector and `b` a subprobability vector on a finite
support `s`, with `b > 0` wherever `h > 0`. Then `∑ (√h - √b)² ≤ ∑ h log(h/b)`. -/
theorem hellinger_le_defect (s : Finset ι) (h b : ι → ℝ)
    (hh0 : ∀ i ∈ s, 0 ≤ h i) (hsum : ∑ i ∈ s, h i = 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbsum : ∑ i ∈ s, b i ≤ 1)
    (hpos : ∀ i ∈ s, 0 < h i → 0 < b i) :
    ∑ i ∈ s, (Real.sqrt (h i) - Real.sqrt (b i)) ^ 2 ≤ defect s h b := by
  have key : ∀ i ∈ s, (Real.sqrt (h i) - Real.sqrt (b i)) ^ 2
      ≤ h i * Real.log (h i / b i) + (b i - h i) := by
    intro i hi
    have e : (Real.sqrt (h i) - Real.sqrt (b i)) ^ 2
        = h i + b i - 2 * (Real.sqrt (h i) * Real.sqrt (b i)) := by
      rw [sub_sq, Real.sq_sqrt (hh0 i hi), Real.sq_sqrt (hb0 i hi)]; ring
    rw [e]
    rcases (hh0 i hi).lt_or_eq with hp | hz
    · have := term_bound hp (hpos i hi hp); linarith
    · rw [← hz]; simp
  unfold defect
  calc ∑ i ∈ s, (Real.sqrt (h i) - Real.sqrt (b i)) ^ 2
      ≤ ∑ i ∈ s, (h i * Real.log (h i / b i) + (b i - h i)) := Finset.sum_le_sum key
    _ = ∑ i ∈ s, h i * Real.log (h i / b i) + (∑ i ∈ s, b i - ∑ i ∈ s, h i) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ s, h i * Real.log (h i / b i) := by linarith

/-- Scope: same hypotheses; the L1 distance satisfies `∑ |h - b| ≤ 2 √(defect)`,
via the finite Cauchy–Schwarz inequality. -/
theorem l1_le (s : Finset ι) (h b : ι → ℝ)
    (hh0 : ∀ i ∈ s, 0 ≤ h i) (hsum : ∑ i ∈ s, h i = 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbsum : ∑ i ∈ s, b i ≤ 1)
    (hpos : ∀ i ∈ s, 0 < h i → 0 < b i) :
    ∑ i ∈ s, |h i - b i| ≤ 2 * Real.sqrt (defect s h b) := by
  have hA := hellinger_le_defect s h b hh0 hsum hb0 hbsum hpos
  have hA0 : 0 ≤ ∑ i ∈ s, (Real.sqrt (h i) - Real.sqrt (b i)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have habs : ∀ i ∈ s, |h i - b i|
      = |Real.sqrt (h i) - Real.sqrt (b i)| * (Real.sqrt (h i) + Real.sqrt (b i)) := by
    intro i hi
    have e : h i - b i
        = (Real.sqrt (h i) - Real.sqrt (b i)) * (Real.sqrt (h i) + Real.sqrt (b i)) := by
      have e1 := Real.sq_sqrt (hh0 i hi)
      have e2 := Real.sq_sqrt (hb0 i hi)
      linear_combination e2 - e1
    rw [e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [Finset.sum_congr rfl habs]
  have hCS : (∑ i ∈ s, |Real.sqrt (h i) - Real.sqrt (b i)|
        * (Real.sqrt (h i) + Real.sqrt (b i))) ^ 2
      ≤ (∑ i ∈ s, (Real.sqrt (h i) - Real.sqrt (b i)) ^ 2)
        * (∑ i ∈ s, (Real.sqrt (h i) + Real.sqrt (b i)) ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => |Real.sqrt (h i) - Real.sqrt (b i)|)
      (fun i => Real.sqrt (h i) + Real.sqrt (b i))
    simpa only [sq_abs] using this
  have hB : ∑ i ∈ s, (Real.sqrt (h i) + Real.sqrt (b i)) ^ 2 ≤ 4 := by
    calc ∑ i ∈ s, (Real.sqrt (h i) + Real.sqrt (b i)) ^ 2
        ≤ ∑ i ∈ s, (2 * h i + 2 * b i) := by
          apply Finset.sum_le_sum
          intro i hi
          have e1 := Real.sq_sqrt (hh0 i hi)
          have e2 := Real.sq_sqrt (hb0 i hi)
          nlinarith [sq_nonneg (Real.sqrt (h i) - Real.sqrt (b i))]
      _ = 2 * ∑ i ∈ s, h i + 2 * ∑ i ∈ s, b i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 4 := by linarith
  have hL0 : 0 ≤ ∑ i ∈ s, |Real.sqrt (h i) - Real.sqrt (b i)|
      * (Real.sqrt (h i) + Real.sqrt (b i)) :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (abs_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hD0 : 0 ≤ defect s h b := le_trans hA0 hA
  have hS := Real.sq_sqrt hD0
  have hS0 := Real.sqrt_nonneg (defect s h b)
  set L := ∑ i ∈ s, |Real.sqrt (h i) - Real.sqrt (b i)|
      * (Real.sqrt (h i) + Real.sqrt (b i)) with hLdef
  set A := ∑ i ∈ s, (Real.sqrt (h i) - Real.sqrt (b i)) ^ 2 with hAdef
  set B := ∑ i ∈ s, (Real.sqrt (h i) + Real.sqrt (b i)) ^ 2 with hBdef
  have hL2 : L ^ 2 ≤ 4 * defect s h b :=
    calc L ^ 2 ≤ A * B := hCS
      _ ≤ A * 4 := mul_le_mul_of_nonneg_left hB hA0
      _ ≤ defect s h b * 4 := mul_le_mul_of_nonneg_right hA (by norm_num)
      _ = 4 * defect s h b := by ring
  nlinarith [hL2, hS, hS0, hL0]

/-- Scope: same hypotheses; with `β = ∑ b` (shown positive), the distance to the
normalized `b/β` satisfies `∑ |h - b/β| ≤ 4 √(defect)`. -/
theorem normalized_l1_le (s : Finset ι) (h b : ι → ℝ)
    (hh0 : ∀ i ∈ s, 0 ≤ h i) (hsum : ∑ i ∈ s, h i = 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbsum : ∑ i ∈ s, b i ≤ 1)
    (hpos : ∀ i ∈ s, 0 < h i → 0 < b i) :
    0 < ∑ j ∈ s, b j ∧
    ∑ i ∈ s, |h i - b i / ∑ j ∈ s, b j| ≤ 4 * Real.sqrt (defect s h b) := by
  have hL := l1_le s h b hh0 hsum hb0 hbsum hpos
  have hβpos : 0 < ∑ j ∈ s, b j := by
    by_contra hc
    rw [not_lt] at hc
    have hz : ∀ i ∈ s, h i = 0 := by
      intro i hi
      rcases (hh0 i hi).lt_or_eq with hp | hz
      · exfalso
        have hbp := hpos i hi hp
        have := Finset.single_le_sum hb0 hi
        linarith
      · exact hz.symm
    rw [Finset.sum_congr rfl hz] at hsum
    simp at hsum
  refine ⟨hβpos, ?_⟩
  have hnorm : ∀ i ∈ s, |b i - b i / ∑ j ∈ s, b j| = b i / ∑ j ∈ s, b j - b i := by
    intro i hi
    have hle : b i ≤ b i / ∑ j ∈ s, b j := by
      rw [le_div_iff₀ hβpos]
      nlinarith [hb0 i hi, hbsum]
    rw [abs_of_nonpos (by linarith)]
    ring
  have hsd : ∑ i ∈ s, b i / ∑ j ∈ s, b j = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ (ne_of_gt hβpos)]
  have hsumnorm : ∑ i ∈ s, |b i - b i / ∑ j ∈ s, b j| = 1 - ∑ j ∈ s, b j := by
    rw [Finset.sum_congr rfl hnorm, Finset.sum_sub_distrib, hsd]
  have hdef : 1 - ∑ j ∈ s, b j ≤ ∑ i ∈ s, |h i - b i| := by
    have : ∑ i ∈ s, (h i - b i) ≤ ∑ i ∈ s, |h i - b i| :=
      Finset.sum_le_sum (fun i _ => le_abs_self _)
    rw [Finset.sum_sub_distrib, hsum] at this
    exact this
  calc ∑ i ∈ s, |h i - b i / ∑ j ∈ s, b j|
      ≤ ∑ i ∈ s, (|h i - b i| + |b i - b i / ∑ j ∈ s, b j|) :=
        Finset.sum_le_sum (fun i _ => abs_sub_le _ _ _)
    _ = ∑ i ∈ s, |h i - b i| + (1 - ∑ j ∈ s, b j) := by
        rw [Finset.sum_add_distrib, hsumnorm]
    _ ≤ 4 * Real.sqrt (defect s h b) := by linarith

/-- Scope: small-defect form: if `defect ≤ δ` then `∑ |h - b/∑b| ≤ 4 √δ`. -/
theorem normalized_l1_le_of_small (s : Finset ι) (h b : ι → ℝ)
    (hh0 : ∀ i ∈ s, 0 ≤ h i) (hsum : ∑ i ∈ s, h i = 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbsum : ∑ i ∈ s, b i ≤ 1)
    (hpos : ∀ i ∈ s, 0 < h i → 0 < b i) (δ : ℝ) (hδ : defect s h b ≤ δ) :
    ∑ i ∈ s, |h i - b i / ∑ j ∈ s, b j| ≤ 4 * Real.sqrt δ := by
  have h1 := (normalized_l1_le s h b hh0 hsum hb0 hbsum hpos).2
  have h2 := Real.sqrt_le_sqrt hδ
  linarith

end SchreierEntropy

#print axioms SchreierEntropy.hellinger_le_defect
#print axioms SchreierEntropy.l1_le
#print axioms SchreierEntropy.normalized_l1_le
#print axioms SchreierEntropy.normalized_l1_le_of_small
