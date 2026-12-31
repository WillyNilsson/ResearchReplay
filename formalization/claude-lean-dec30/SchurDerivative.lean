-- Scope note (SchurDerivative). We prove the `hderiv` input of `SchurStep` from the weak
-- index inequality, using only continuity at `0`. No derivatives or calculus are used.
-- * `scalar_zero`: let f, g, h be continuous at 0 with h 0 > 0, and suppose that eventually
--   near 0 (for t of both signs) t * f t * h t ≤ (t * g t)^2. Then f 0 = 0.
-- * `deriv_zero_of_family`: let B_t = A_r + t C_t, with each C_t(x,y) continuous at 0 and
--   C_0 = Ad_r. Assume the weak index inequality B_t(v,v) B_t(e,e) ≤ B_t(v,e)^2 holds
--   eventually whenever B_0(e,e) > 0. Then Ad_r(v,v) = 0 for v ∈ ker A_r and A_r(e,e) > 0.
-- * `hderiv_of_families`: the exact `hderiv` hypothesis of `SchurStep.kernel_chain`.
-- * `kernel_chain_of_families`, `radical_trivial_of_families`: the Section 2 results with
--   `hderiv` replaced by the family hypotheses. `hrad` is still assumed as in `SchurStep`.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SchurStep

namespace SchurDerivative

open SchurStep

/-- Scalar lemma: one-sided signs of `t` on both sides of `0` force `f 0 = 0`. -/
theorem scalar_zero (f g h : ℝ → ℝ) (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (hh : ContinuousAt h 0) (h0 : 0 < h 0)
    (hineq : ∀ᶠ t in nhds (0:ℝ), t * f t * h t ≤ (t * g t) ^ 2) : f 0 = 0 := by
  have hφ : ContinuousAt (fun t => f t * h t - t * g t ^ 2) 0 :=
    (hf.mul hh).sub (continuousAt_id.mul (hg.pow 2))
  have key : f 0 * h 0 = 0 := by
    rcases lt_trichotomy (f 0 * h 0) 0 with hlt | heq | hgt
    · exfalso
      have hlt' : f 0 * h 0 - 0 * g 0 ^ 2 < 0 := by linarith
      have hev : ∀ᶠ t in nhds (0:ℝ), f t * h t - t * g t ^ 2 < 0 :=
        Filter.Tendsto.eventually (p := fun y => y < 0) hφ (gt_mem_nhds hlt')
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hineq.and hev)
      have hd : dist (-(ε/2)) (0:ℝ) < ε := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
      obtain ⟨h1, h2⟩ := hball hd
      have htneg : -(ε/2) < 0 := by linarith
      nlinarith [mul_pos_of_neg_of_neg htneg h2]
    · exact heq
    · exfalso
      have hgt' : 0 < f 0 * h 0 - 0 * g 0 ^ 2 := by linarith
      have hev : ∀ᶠ t in nhds (0:ℝ), 0 < f t * h t - t * g t ^ 2 :=
        Filter.Tendsto.eventually (p := fun y => 0 < y) hφ (lt_mem_nhds hgt')
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hineq.and hev)
      have hd : dist (ε/2) (0:ℝ) < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
      obtain ⟨h1, h2⟩ := hball hd
      have htpos : 0 < ε/2 := by linarith
      nlinarith [mul_pos htpos h2]
  exact (mul_eq_zero.mp key).resolve_right h0.ne'

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Zero derivative on the radical for a single index `r`, from the weak index inequality. -/
theorem deriv_zero_of_family (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (r : ℕ)
    (B C : ℝ → V × ℝ → V × ℝ → ℝ)
    (hB0 : ∀ x y, B 0 x y = A Q H r x y)
    (hBC : ∀ t x y, B t x y = B 0 x y + t * C t x y)
    (hC : ∀ x y, ContinuousAt (fun t => C t x y) 0)
    (hC0 : ∀ x y, C 0 x y = Ad Q H r x y)
    (hweak : ∀ v e, 0 < B 0 e e → ∀ᶠ t in nhds (0:ℝ), B t v v * B t e e ≤ B t v e ^ 2)
    (v e : V × ℝ) (hv : ∀ w, A Q H r v w = 0) (he : 0 < A Q H r e e) :
    Ad Q H r v v = 0 := by
  rw [← hC0]
  have he' : 0 < B 0 e e := by rw [hB0]; exact he
  refine scalar_zero (fun t => C t v v) (fun t => C t v e)
    (fun t => A Q H r e e + t * C t e e) (hC v v) (hC v e) ?_ ?_ ?_
  · exact continuousAt_const.add (continuousAt_id.mul (hC e e))
  · show 0 < A Q H r e e + 0 * C 0 e e
    simpa using he
  · filter_upwards [hweak v e he'] with t ht
    have h1 : B t v v = t * C t v v := by rw [hBC, hB0, hv]; ring
    have h2 : B t e e = A Q H r e e + t * C t e e := by rw [hBC, hB0]
    have h3 : B t v e = t * C t v e := by rw [hBC, hB0, hv]; ring
    rw [h1, h2, h3] at ht
    show t * C t v v * (A Q H r e e + t * C t e e) ≤ (t * C t v e) ^ 2
    linarith

/-- The hypothesis `hderiv` of `SchurStep.kernel_chain`, derived from families `B_r(t)`. -/
theorem hderiv_of_families (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ)
    (B C : ℕ → ℝ → V × ℝ → V × ℝ → ℝ)
    (hB0 : ∀ r, r ≤ d + 1 → ∀ x y, B r 0 x y = A Q H r x y)
    (hBC : ∀ r, r ≤ d + 1 → ∀ t x y, B r t x y = B r 0 x y + t * C r t x y)
    (hC : ∀ r, r ≤ d + 1 → ∀ x y, ContinuousAt (fun t => C r t x y) 0)
    (hC0 : ∀ r, r ≤ d + 1 → ∀ x y, C r 0 x y = Ad Q H r x y)
    (hweak : ∀ r, r ≤ d + 1 → ∀ v e, 0 < B r 0 e e →
      ∀ᶠ t in nhds (0:ℝ), B r t v v * B r t e e ≤ B r t v e ^ 2) :
    ∀ r, r ≤ d + 1 → ∀ v e : V × ℝ,
      (∀ w, A Q H r v w = 0) → 0 < A Q H r e e → Ad Q H r v v = 0 := by
  intro r hr v e hv he
  exact deriv_zero_of_family Q H r (B r) (C r) (hB0 r hr) (hBC r hr) (hC r hr)
    (hC0 r hr) (hweak r hr) v e hv he

/-- Section 2 kernel chain with `hderiv` replaced by the family hypotheses. -/
theorem kernel_chain_of_families (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ)
    (hd : 1 ≤ d)
    (hsymm : ∀ i x y, Q i x y = Q i y x)
    (hvanish : ∀ i, d < i → ∀ x y, Q i x y = 0)
    (hpos : ∀ i, i ≤ d → 0 < Q i H H)
    (B C : ℕ → ℝ → V × ℝ → V × ℝ → ℝ)
    (hB0 : ∀ r, r ≤ d + 1 → ∀ x y, B r 0 x y = A Q H r x y)
    (hBC : ∀ r, r ≤ d + 1 → ∀ t x y, B r t x y = B r 0 x y + t * C r t x y)
    (hC : ∀ r, r ≤ d + 1 → ∀ x y, ContinuousAt (fun t => C r t x y) 0)
    (hC0 : ∀ r, r ≤ d + 1 → ∀ x y, C r 0 x y = Ad Q H r x y)
    (hweak : ∀ r, r ≤ d + 1 → ∀ v e, 0 < B r 0 e e →
      ∀ᶠ t in nhds (0:ℝ), B r t v v * B r t e e ≤ B r t v e ^ 2)
    (hrad : ∀ r, 1 ≤ r → r ≤ d + 1 → ∀ v e : V × ℝ,
      0 < A Q H r e e → A Q H r v v = 0 → A Q H r v e = 0 → ∀ w, A Q H r v w = 0)
    (D : V) (hD : ∀ w, Q 0 D w = 0) :
    ∀ r, 1 ≤ r → r ≤ d + 1 → ∀ w, A Q H r (D, -(Q 1 D H / Q 0 H H)) w = 0 :=
  kernel_chain Q H d hd hsymm hvanish hpos
    (hderiv_of_families Q H d B C hB0 hBC hC hC0 hweak) hrad D hD

/-- Section 2 strictness with `hderiv` replaced by the family hypotheses. -/
theorem radical_trivial_of_families (Q : ℕ → LinearMap.BilinForm ℝ V) (H : V) (d : ℕ)
    (hd : 1 ≤ d)
    (hsymm : ∀ i x y, Q i x y = Q i y x)
    (hvanish : ∀ i, d < i → ∀ x y, Q i x y = 0)
    (hpos : ∀ i, i ≤ d → 0 < Q i H H)
    (hnondeg : ∀ x, (∀ w, Q d x w = 0) → x = 0)
    (B C : ℕ → ℝ → V × ℝ → V × ℝ → ℝ)
    (hB0 : ∀ r, r ≤ d + 1 → ∀ x y, B r 0 x y = A Q H r x y)
    (hBC : ∀ r, r ≤ d + 1 → ∀ t x y, B r t x y = B r 0 x y + t * C r t x y)
    (hC : ∀ r, r ≤ d + 1 → ∀ x y, ContinuousAt (fun t => C r t x y) 0)
    (hC0 : ∀ r, r ≤ d + 1 → ∀ x y, C r 0 x y = Ad Q H r x y)
    (hweak : ∀ r, r ≤ d + 1 → ∀ v e, 0 < B r 0 e e →
      ∀ᶠ t in nhds (0:ℝ), B r t v v * B r t e e ≤ B r t v e ^ 2)
    (hrad : ∀ r, 1 ≤ r → r ≤ d + 1 → ∀ v e : V × ℝ,
      0 < A Q H r e e → A Q H r v v = 0 → A Q H r v e = 0 → ∀ w, A Q H r v w = 0)
    (D : V) (hD : ∀ w, Q 0 D w = 0) : D = 0 :=
  radical_trivial Q H d hd hsymm hvanish hpos hnondeg
    (hderiv_of_families Q H d B C hB0 hBC hC hC0 hweak) hrad D hD

end SchurDerivative

#print axioms SchurDerivative.scalar_zero
#print axioms SchurDerivative.deriv_zero_of_family
#print axioms SchurDerivative.hderiv_of_families
#print axioms SchurDerivative.kernel_chain_of_families
#print axioms SchurDerivative.radical_trivial_of_families
