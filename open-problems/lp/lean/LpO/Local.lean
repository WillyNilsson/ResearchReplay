import LpO.Bits

/-!
# Directional average on a single cube
We keep a free scale d in the two terms. This avoids any asymptotic
notation and makes the argument work for every real p ≥ 2.
-/
noncomputable section
open Finset
namespace LpO

def factor (p : ℝ) := 4 * p^2 * (2:ℝ)^(p-2)

theorem factor_pos {p : ℝ} (hp : 2 ≤ p) : 0 < factor p := by
  have : 0 < p := by linarith
  unfold factor
  positivity

theorem weighted {p d x w : ℝ} (hp : 2 ≤ p) (hd : 0 < d) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    x^(p-2) * w ≤ x^p / d^2 + d^(p-2) * w^(p/2) := by
  have hp' : 0 ≤ p-2 := by linarith
  by_cases h : d^2 * w ≤ x^2
  · have hh : x^(p-2) * x^2 = x^p := by
      rw [← Real.rpow_two,← Real.rpow_add_of_nonneg hx hp' (by norm_num),sub_add_cancel]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < d^2),mul_right_comm,mul_assoc,← hh]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have he : x ≤ d * Real.sqrt w := by
    have := Real.sq_sqrt hw
    have hb : (d * Real.sqrt w)^2 = d^2*w := by rw [mul_pow,this]
    nlinarith [show 0 ≤ d * Real.sqrt w by positivity]
  apply le_add_of_nonneg_of_le (by positivity)
  apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx he hp') hw).trans
  rw [Real.mul_rpow hd.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul hw,mul_assoc,
    ← Real.rpow_add_one' hw (by linarith),show (1:ℝ)/2*(p-2)+1 = p/2 by ring]

variable {k : ℕ} {p d : ℝ}

theorem gap_moment (hp : 2 ≤ p) (g : Bits k → ℝ) (c : ℝ) :
    (av (fun e ↦ (g e-c)^2))^(p/2) ≤ av (fun e ↦ |g e-c|^p) := by
  have h (e : Bits k) : ((g e-c)^2)^(p/2) = |g e-c|^p := by
    rw [← sq_abs,← Real.rpow_natCast_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  simpa only [h] using av.jensen (by linarith : 1 ≤ p/2)
    (fun e ↦ sq_nonneg (g e-c))

theorem local_scalar (hp : 2 ≤ p) (hd : 0 < d) (g : Bits k → ℝ) (c : ℝ) :
    ∑ i, (maz p (fix i true g) - maz p (fix i false g))^2 ≤
      factor p * (av (fun e ↦ |g e|^p) / d^2 + d^(p-2) * av (fun e ↦ |g e-c|^p)) := by
  let x := av (fun e ↦ |g e|)
  let w := av (fun e ↦ (g e-c)^2)
  have hx : 0 ≤ x := av.nonneg fun _ ↦ abs_nonneg _
  have hw : 0 ≤ w := av.nonneg fun _ ↦ sq_nonneg _
  have h (i : Fin k) : (maz p (fix i true g) - maz p (fix i false g))^2 ≤
      factor p * (x^(p-2)*(coef g i)^2) := by
    apply (maz_upper hp (fix_abs g i true) (fix_abs g i false)).trans
    rw [fix_diff,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx]
    unfold factor x
    exact le_of_eq (by ring)
  apply (sum_le_sum (s := univ) (fun i _ ↦ h i)).trans
  rw [← Finset.mul_sum,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (factor_pos hp).le
  apply (mul_le_mul_of_nonneg_left (bessel g c) (by positivity : 0 ≤ x^(p-2))).trans
  apply (weighted hp hd hx hw).trans
  exact add_le_add (div_le_div_of_nonneg_right
    (av.jensen (by linarith : 1 ≤ p) (fun i ↦ abs_nonneg (g i))) (by positivity))
    (mul_le_mul_of_nonneg_left (gap_moment hp g c) (by positivity))

end LpO
