module

public import Nilsson.FiniteCycleAnswer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact character asymptotics by local rescaling

The local data are stated after changing variables by a^(-1/2).
They include the Taylor limit, an upper quadratic bound with
integrable Gaussian, and the gap outside the coordinate charts.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Filter Real MeasureTheory
open scoped Topology

/-- Rescaled second-order Taylor control on the absolute trace gives
the full Gaussian pointwise limit. -/
theorem gaussian_limit (u : ℕ → ℝ) (q : ℝ)
    (hu : Tendsto (fun n : ℕ => n * (u n - 1)) atTop (𝓝 (-q))) :
    Tendsto (fun n => u n ^ (2*n)) atTop (𝓝 (exp (-2*q))) := by
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hone : Tendsto u atTop (𝓝 1) := by
    have H := (hu.div_atTop hc).add_const 1
    rw [zero_add] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [mul_div_cancel_left₀,Nat.cast_ne_zero.mpr hn.ne']
  have hp := hone.eventually (lt_mem_nhds zero_lt_one)
  have hl : Tendsto (fun n : ℕ => n * log (u n)) atTop (𝓝 (-q)) := by
    have hh := hu.div hone one_ne_zero
    rw [div_one] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hu
    · filter_upwards [hp] with n hn
      have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
      rw [log_inv] at hb
      rw [Pi.div_apply,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      rw [sub_div,div_self hn.ne',one_div]
      linarith
    filter_upwards [hp] with n hn
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hn) (Nat.cast_nonneg _)
  have ht := (hl.const_mul 2).rexp
  rw [show (2:ℝ) * -q = -2*q by ring] at ht
  apply ht.congr'
  filter_upwards [hp] with n hn
  rw [← mul_assoc,← Nat.cast_ofNat (n:=2),← Nat.cast_mul,← Real.log_pow,exp_log (pow_pos hn _)]

/-- Pointwise domination follows from a one-sided local quadratic
bound. A zero value also represents the cutoff outside a chart. -/
theorem gaussian_bound {u c : ℝ} {a : ℕ} (ha : 0 < a) (hu : 0 ≤ u)
    (hb : u = 0 ∨ (a:ℝ)*(u-1) ≤ -c) :
    u^(2*a) ≤ exp (-2*c) := by
  rcases hu.eq_or_lt with he|hp
  · rw [← he,zero_pow (by omega : 2*a ≠ 0)]
    exact (exp_pos _).le
  have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (Nat.cast_nonneg a)
  rw [← exp_log (pow_pos hp (2*a)),exp_le_exp,log_pow,Nat.cast_mul,Nat.cast_ofNat]
  linarith [hb.resolve_left hp.ne']

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {b h : ℕ} {c : ℕ → ℕ}

/-- The disjoint union of the rescaled charts at the trace maxima.
The integrand is zero off the changing chart domains. The density at
n = 0 may be chosen zero since only eventual equality is needed. -/
structure Charts (μ : Measure Ω) (b : ℕ) (c : ℕ → ℕ) (h : ℕ) where
  trace : ℕ → Ω → ℝ
  J : ℕ → Ω → ℝ
  q : Ω → ℝ
  minor : Ω → ℝ
  density : Ω → ℝ
  M : ℝ
  tail : ℕ → ℝ
  gap : ℝ
  nonzero : 0 < μ Set.univ
  betti : 0 < b
  taylor : ∀ x, Tendsto (fun n : ℕ => n * (trace n x - 1)) atTop (𝓝 (-q x))
  jacobian : ∀ x, Tendsto (fun n => J n x) atTop (𝓝 (density x))
  mass : ∀ x, 0 < density x
  jac_zero : ∀ x, J 0 x = 0
  jac_bound : ∀ n x, |J n x| ≤ M
  nonneg : ∀ n x, 0 ≤ trace n x
  quadratic : ∀ n x, trace n x = 0 ∨ (n:ℝ) * (trace n x - 1) ≤ -minor x
  measurable : ∀ n, AEStronglyMeasurable (fun x => J n x * (trace n x)^(2*n)) μ
  majorant : Integrable (fun x => M * exp (-2 * minor x)) μ
  gaussian : Integrable (fun x => density x * exp (-2 * q x)) μ
  strict : 0 < gap
  away : ∀ᶠ n in atTop, ‖tail n‖ ≤ (n:ℝ)^((h:ℝ)/2) * exp (-gap * n)
  integral : ∀ᶠ n in atTop, ratio b c h n =
    (∫ x, J n x * (trace n x)^(2*n) ∂μ) + tail n

namespace Charts

variable (A : Charts μ b c h)

theorem major (n : ℕ) (x : Ω) :
    ‖A.J n x * (A.trace n x)^(2*n)‖ ≤ A.M * exp (-2 * A.minor x) := by
  have hm := A.jac_bound n x
  have hp := (abs_nonneg _).trans hm
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [A.jac_zero,zero_mul,norm_zero]
    exact mul_nonneg hp (exp_pos _).le
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (A.nonneg n x) _)]
  exact mul_le_mul hm (gaussian_bound hn (A.nonneg n x) (A.quadratic n x))
    (pow_nonneg (A.nonneg n x) _) hp

include A in
theorem leading : Leading b c h := by
  let f := fun x => A.density x * exp (-2 * A.q x)
  have hp (x : Ω) : 0 < f x := mul_pos (A.mass x) (exp_pos _)
  have hi : 0 < ∫ x, f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) A.gaussian]
    rw [show Function.support f = Set.univ from
      Set.eq_univ_of_forall (fun x => (hp x).ne')]
    exact A.nonzero
  refine ⟨A.betti,_,hi,?_⟩
  have ht : Tendsto (fun n => ∫ x, A.J n x * (A.trace n x)^(2*n) ∂μ) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ A.measurable A.majorant
      (fun n => Eventually.of_forall (A.major n)) ?_
    exact Eventually.of_forall fun x => (A.jacobian x).mul
      (gaussian_limit _ _ (A.taylor x))
  have hz : Tendsto A.tail atTop (𝓝 0) :=
    squeeze_zero_norm' A.away ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ A.strict).comp
      tendsto_natCast_atTop_atTop)
  have H := ht.add hz
  rw [add_zero] at H
  exact H.congr' (A.integral.mono fun _ h => h.symm)

end Charts
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.gaussian_limit
#print axioms Nilsson.FiniteCycle.gaussian_bound
#print axioms Nilsson.FiniteCycle.Charts.leading
