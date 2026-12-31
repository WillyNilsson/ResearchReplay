module

public import Nilsson.MomentTail
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Power saving after the orbit bound

In the second-moment proof, divide the BSS orbit estimate by t²,
discard the three exceptional regions and sum over dyadic scales.
The constants below are uniform over arbitrary finite sets of
contributing scales and leading coefficients. X and Y are the
height parameter and a bound for |a|, respectively.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

/-- The right hand side of BSSbound, prior to dividing by the multiplicity. -/
def orbitBound (X t ε : ℝ) (n : ℕ) :=
  nu n * ((n : ℝ)*X)^(19/4 + ε) * ((n : ℝ)*t^2)^(1/2 : ℝ)

def base (n : ℕ) := (n : ℝ)^(21/4 : ℝ) * nu n

theorem base_nonneg (n : ℕ) : 0 ≤ base n :=
  mul_nonneg (by positivity) (nu_nonneg n)

theorem orbit_factor {X t : ℝ} (hX : 0 < X) (ht : 0 < t) (ε : ℝ)
    {n : ℕ} (hn : 0 < n) :
    orbitBound X t ε n / t^2 =
      X^(19/4 : ℝ) * ((n : ℝ)*X)^ε * (base n / t) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have he : (t^2)^(1/2 : ℝ) = t := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
  have hf : (n : ℝ)^(21/4 : ℝ) = (n : ℝ)^(19/4 : ℝ) * (n : ℝ)^(1/2 : ℝ) := by
    rw [← Real.rpow_add hn']
    norm_num
  rw [orbitBound, Real.rpow_add (by positivity), Real.mul_rpow hn'.le hX.le,
    Real.mul_rpow hn'.le (sq_nonneg t), he, base, hf]
  rw [show t^2 = t*t by ring, ← div_div, ← mul_assoc, mul_div_cancel_right₀ _ ht.ne']
  ring

/-- Either a high scale, small leading coefficient, or a large powerful part. -/
def Exceptional (X D t : ℝ) (n : ℕ) :=
  D ≤ t ∨ (n : ℝ)*D ≤ X ∨ D ≤ (r n : ℝ)

theorem large_part {D t : ℝ} (ht : 1 ≤ t) (hD : 1 ≤ D)
    {n : ℕ} (hn : 0 < n) (h : D ≤ t ∨ D ≤ (r n : ℝ)) :
    D^(1/10 : ℝ) * (base n / t) ≤ t^(-9/10 : ℝ) * weight n := by
  have hr : 1 ≤ (r n : ℝ) := by exact_mod_cast r_pos hn.ne'
  have ht' : 0 < t := by linarith
  have hl : D ≤ t * (r n : ℝ) := by
    rcases h with h | h
    · exact h.trans (le_mul_of_one_le_right ht'.le hr)
    · exact h.trans (le_mul_of_one_le_left (by positivity) ht)
  have he : t^(1/10 : ℝ) / t = t^(-9/10 : ℝ) := by
    rw [← Real.rpow_sub_one ht'.ne']
    norm_num
  have hc := Real.rpow_le_rpow (by linarith : 0 ≤ D) hl (by norm_num : (0 : ℝ) ≤ 1/10)
  rw [Real.mul_rpow ht'.le (by positivity)] at hc
  refine le_trans (mul_le_mul_of_nonneg_right hc (div_nonneg (base_nonneg _) ht'.le)) ?_
  change _ ≤ _ * (base n * (r n : ℝ)^(1/10 : ℝ))
  rw [← he]
  exact le_of_eq (by ring)

theorem ordinary_part {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : 0 < n) :
    base n / t ≤ t^(-9/10 : ℝ) * weight n := by
  simpa using large_part ht (le_refl 1) hn (Or.inl ht)


private theorem weighted_subset {S : Finset ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ Y) :
    (∑ n ∈ S, weight n) ≤ 4 * eulerBound * Y^(1/4 : ℝ) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nonneg _))
    (weighted_sum_real hY)
  intro n hn
  obtain ⟨hl,hu⟩ := hS n hn
  exact mem_Icc.mpr ⟨hl,Nat.le_floor hu⟩

private theorem saving_small {X Y D : ℝ} (hX : 0 < X) (hY : X ≤ Y) (hD : 1 ≤ D) :
    D^(1/10 : ℝ) * (X / D)^(1/4 : ℝ) ≤ Y^(1/4 : ℝ) := by
  have hd : 0 < D := by linarith
  calc
    _ ≤ D^(1/4 : ℝ) * (X / D)^(1/4 : ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hD (by norm_num)) (by positivity)
    _ = X^(1/4 : ℝ) := by
      rw [← Real.mul_rpow hd.le (by positivity), mul_div_cancel₀ _ hd.ne']
    _ ≤ _ := Real.rpow_le_rpow hX.le hY (by norm_num)

/-- A bound for the union of the three exceptional regions at one scale,
after multiplying the left hand side by D^(1/10). -/
theorem exceptional_base {X Y D t : ℝ} (hX : 0 < X) (hY : X ≤ Y)
    (hD : 1 ≤ D) (ht : 1 ≤ t)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ Y ∧ Exceptional X D t n) :
    (∑ n ∈ S, D^(1/10 : ℝ) * (base n / t)) ≤
      t^(-9/10 : ℝ) * (8 * eulerBound * Y^(1/4 : ℝ)) := by
  have hd : 0 < D := by linarith
  have ht' : 0 < t := by linarith
  have hE := euler_pos
  let small (n : ℕ) := (n : ℝ) * D ≤ X
  have h₁ : (∑ n ∈ S.filter small, D^(1/10 : ℝ) * (base n / t)) ≤
      t^(-9/10 : ℝ) * (4 * eulerBound * Y^(1/4 : ℝ)) := by
    have H (n : ℕ) (hn : n ∈ S.filter small) : 0 < n ∧ (n : ℝ) ≤ X/D :=
      ⟨(hS _ (mem_filter.mp hn).1).1, (le_div_iff₀ hd).mpr (mem_filter.mp hn).2⟩
    calc
      _ ≤ ∑ n ∈ S.filter small, D^(1/10 : ℝ) * (t^(-9/10 : ℝ) * weight n) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
          (ordinary_part ht (H n hn).1) (by positivity)
      _ ≤ D^(1/10 : ℝ) * (t^(-9/10 : ℝ) * (4*eulerBound*(X/D)^(1/4 : ℝ))) := by
        rw [← mul_sum, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (weighted_subset (by positivity) H) (by positivity)) (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left (saving_small hX hY hD)
          (by positivity : 0 ≤ t^(-9/10 : ℝ)*eulerBound)]
  have h₂ : (∑ n ∈ S.filter (fun n => ¬ small n), D^(1/10 : ℝ) * (base n / t)) ≤
      t^(-9/10 : ℝ) * (4 * eulerBound * Y^(1/4 : ℝ)) := by
    calc
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ small n), t^(-9/10 : ℝ) * weight n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨h,hs⟩ := mem_filter.mp hn
        obtain ⟨hl,_,hbad⟩ := hS n h
        exact large_part ht hD hl (hbad.imp_right fun h => h.resolve_left hs)
      _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (weighted_subset (hX.le.trans hY) ?_) (by positivity)
        intro n hn
        have h := hS _ (mem_filter.mp hn).1
        exact ⟨h.1,h.2.1⟩
  rw [← sum_filter_add_sum_filter_not S small]
  linarith only [h₁,h₂]


/-- The factor left after summing |a| and removing t^(-9/10). -/
def budget (X Y ε : ℝ) :=
  X^(19/4 : ℝ) * (Y*X)^ε * (8 * eulerBound * Y^(1/4 : ℝ))

theorem exceptional_scale {X Y D t ε : ℝ} (hX : 0 < X) (hY : X ≤ Y)
    (hD : 1 ≤ D) (ht : 1 ≤ t) (hε : 0 ≤ ε)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ Y ∧ Exceptional X D t n) :
    D^(1/10 : ℝ) * (∑ n ∈ S, orbitBound X t ε n / t^2) ≤
      t^(-9/10 : ℝ) * budget X Y ε := by
  have hd : 0 < D := by linarith
  have ht' : 0 < t := by linarith
  have hy : 0 < Y := hX.trans_le hY
  calc
    _ ≤ ∑ n ∈ S, (X^(19/4 : ℝ) * (Y*X)^ε) * (D^(1/10 : ℝ) * (base n / t)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu,_⟩ := hS n hn
      rw [orbit_factor hX ht' ε hl, mul_left_comm]
      have h := base_nonneg n
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hu hX.le) hε)
        (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, budget, mul_left_comm (t^(-9/10 : ℝ))]
      exact mul_le_mul_of_nonneg_left (exceptional_base hX hY hD ht hS) (by positivity)

def scaleRatio := (2 : ℝ)^(-9/10 : ℝ)

theorem scaleRatio_nonneg : 0 ≤ scaleRatio := by unfold scaleRatio; positivity

theorem scaleRatio_lt : scaleRatio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- A finite form of the dyadic estimate. The finite set J need not be an interval. -/
theorem dyadic_bound {X Y D ε : ℝ} (hX : 0 < X) (hY : X ≤ Y)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (J : Finset ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ j ∈ J, ∀ n ∈ S j, 0 < n ∧ (n : ℝ) ≤ Y ∧ Exceptional X D (2^j) n) :
    D^(1/10 : ℝ) * (∑ j ∈ J, ∑ n ∈ S j, orbitBound X (2^j) ε n / (2^j)^2) ≤
      (1-scaleRatio)⁻¹ * budget X Y ε := by
  have hy : 0 < Y := hX.trans_le hY
  have hE := euler_pos
  calc
    _ ≤ ∑ j ∈ J, scaleRatio^j * budget X Y ε := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      rw [scaleRatio, ← Real.rpow_mul_natCast (by norm_num), mul_comm (-9/10 : ℝ),
        Real.rpow_natCast_mul (by norm_num)]
      exact exceptional_scale hX hY hD (one_le_pow₀ (by norm_num)) hε (hS j hj)
    _ ≤ _ := by
      rw [← sum_mul, ← tsum_geometric_of_lt_one scaleRatio_nonneg scaleRatio_lt]
      apply mul_le_mul_of_nonneg_right _ (by unfold budget; positivity)
      exact (summable_geometric_of_lt_one scaleRatio_nonneg scaleRatio_lt).sum_le_tsum _
        fun _ _ => pow_nonneg scaleRatio_nonneg _

end Nilsson.Moment
end
