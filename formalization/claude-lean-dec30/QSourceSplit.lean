import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace QSourceSplit

/-- Branch payoff `L(t) = max 0 (sqrt((1-t²)D² + t²d²) - hD)`. -/
noncomputable def L (D d h t : ℝ) : ℝ :=
  max 0 (Real.sqrt ((1 - t ^ 2) * D ^ 2 + t ^ 2 * d ^ 2) - h * D)

/-- Threshold `k_a = sqrt((1-a)/(1+a))`. -/
noncomputable def k (a : ℝ) : ℝ := Real.sqrt ((1 - a) / (1 + a))

/-- The piecewise function `G_a(h)`. -/
noncomputable def G (a h : ℝ) : ℝ :=
  if h ≤ k a then Real.sqrt (1 - a ^ 2) - h else (1 - a) * (1 / h - h) / 2

lemma mul_le_sqrt {c D X : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D) (h : c ^ 2 * D ^ 2 ≤ X) :
    c * D ≤ Real.sqrt X := by
  have h1 := Real.sqrt_le_sqrt h
  rw [show c ^ 2 * D ^ 2 = (c * D) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hc hD)] at h1
  exact h1

lemma L_ge {D d h t c : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D) (hct : c ^ 2 ≤ 1 - t ^ 2) :
    c * D - h * D ≤ L D d h t := by
  unfold L
  have h1 : c ^ 2 * D ^ 2 ≤ (1 - t ^ 2) * D ^ 2 + t ^ 2 * d ^ 2 := by
    have := mul_le_mul_of_nonneg_right hct (sq_nonneg D)
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg d)]
  have h2 := mul_le_sqrt hc hD h1
  exact le_trans (by linarith) (le_max_right _ _)

lemma k_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : k a ^ 2 = (1 - a) / (1 + a) :=
  Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

/-- The two formulas for `G_a` agree at `h = k_a`. -/
theorem G_eq_at_k {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Real.sqrt (1 - a ^ 2) - k a = (1 - a) * (1 / k a - k a) / 2 := by
  have hne : (1 + a) ≠ 0 := by intro h; linarith
  have hkpos : 0 < k a := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hk2 := k_sq ha0 ha1
  have hk2' : k a ^ 2 * (1 + a) = 1 - a := by rw [hk2]; field_simp
  have hs : Real.sqrt (1 - a ^ 2) = k a * (1 + a) := by
    have e : 1 - a ^ 2 = (k a * (1 + a)) ^ 2 := by
      linear_combination (-(1 + a)) * hk2'
    rw [e, Real.sqrt_sq (mul_nonneg hkpos.le (by linarith))]
  have e1 : (1 - a) * (1 / k a) = k a * (1 + a) := by
    rw [mul_one_div, div_eq_iff hkpos.ne']
    linear_combination (-1 : ℝ) * hk2'
  rw [hs]
  have : (1 - a) * (1 / k a - k a) = (1 - a) * (1 / k a) - (1 - a) * k a := by ring
  rw [this, e1]
  ring

/-- `sqrt(1 - t₀²) = 2h/(1+h²)` for `t₀ = (1-h²)/(1+h²)`, `h ≥ 0`. -/
theorem sqrt_t0 {h : ℝ} (hh0 : 0 ≤ h) :
    Real.sqrt (1 - ((1 - h ^ 2) / (1 + h ^ 2)) ^ 2) = 2 * h / (1 + h ^ 2) := by
  have hq : 0 < 1 + h ^ 2 := by linarith [sq_nonneg h]
  have hne : (1 + h ^ 2) ≠ 0 := hq.ne'
  have e : 1 - ((1 - h ^ 2) / (1 + h ^ 2)) ^ 2 = (2 * h / (1 + h ^ 2)) ^ 2 := by
    field_simp; ring
  rw [e, Real.sqrt_sq (div_nonneg (by linarith) hq.le)]

/-- Scope: explicit one- or two-point mixture (p,t) with mean `a` whose payoff is at
least `D * G_a(h)`; no maximizer is postulated. -/
theorem source_split (a h D d : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hd : 0 ≤ d) (hdD : d ≤ D) :
    ∃ p t : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p * t + (1 - p) * 1 = a ∧
      D * G a h ≤ p * L D d h t + (1 - p) * L D d h 1 := by
  have hD : 0 ≤ D := le_trans hd hdD
  by_cases hk : h ≤ k a
  · refine ⟨1, a, by norm_num, le_refl _, ha0.le, ha1.le, by ring, ?_⟩
    have hs0 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have hc := Real.sqrt_nonneg (1 - a ^ 2)
    have hc2 : Real.sqrt (1 - a ^ 2) ^ 2 ≤ 1 - a ^ 2 := (Real.sq_sqrt hs0).le
    have hL := L_ge (d := d) (h := h) (t := a) hc hD hc2
    unfold G
    rw [if_pos hk]
    have e : 1 * L D d h a + (1 - 1) * L D d h 1 = L D d h a := by ring
    rw [e]
    have e2 : D * (Real.sqrt (1 - a ^ 2) - h) = Real.sqrt (1 - a ^ 2) * D - h * D := by ring
    linarith
  · have hk' : k a < h := lt_of_not_ge hk
    have hkpos : 0 ≤ k a := Real.sqrt_nonneg _
    have hhpos : 0 < h := lt_of_le_of_lt hkpos hk'
    have hhne : h ≠ 0 := hhpos.ne'
    have hne : (1 + a) ≠ 0 := by intro h; linarith
    have hk2 := k_sq ha0 ha1
    have hh2 : (1 - a) < h ^ 2 * (1 + a) := by
      have hlt : k a ^ 2 < h ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hk') (by linarith : 0 < h + k a)]
      have e : (1 - a) = k a ^ 2 * (1 + a) := by rw [hk2]; field_simp
      nlinarith [mul_lt_mul_of_pos_right hlt (by linarith : (0:ℝ) < 1 + a)]
    have hq : 0 < 1 + h ^ 2 := by linarith [sq_nonneg h]
    have hqne : (1 + h ^ 2) ≠ 0 := hq.ne'
    have h2pos : 0 < 2 * h ^ 2 := by nlinarith
    have hp0 : 0 ≤ (1 - a) * (1 + h ^ 2) / (2 * h ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) hq.le) h2pos.le
    have hp1 : (1 - a) * (1 + h ^ 2) / (2 * h ^ 2) ≤ 1 := by
      rw [div_le_one h2pos]; nlinarith
    refine ⟨(1 - a) * (1 + h ^ 2) / (2 * h ^ 2), (1 - h ^ 2) / (1 + h ^ 2), hp0, hp1,
      ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (by nlinarith) hq.le
    · rw [div_le_one hq]; nlinarith [sq_nonneg h]
    · field_simp; ring
    · have hc : 0 ≤ 2 * h / (1 + h ^ 2) := div_nonneg (by linarith) hq.le
      have hct : (2 * h / (1 + h ^ 2)) ^ 2 ≤ 1 - ((1 - h ^ 2) / (1 + h ^ 2)) ^ 2 := by
        apply le_of_eq; field_simp; ring
      have hLt := L_ge (d := d) (h := h) (t := (1 - h ^ 2) / (1 + h ^ 2)) hc hD hct
      have hL1 : 0 ≤ L D d h 1 := le_max_left _ _
      unfold G
      rw [if_neg hk]
      have key : (1 - a) * (1 + h ^ 2) / (2 * h ^ 2) *
          (2 * h / (1 + h ^ 2) * D - h * D) = D * ((1 - a) * (1 / h - h) / 2) := by
        field_simp; ring
      have m1 := mul_le_mul_of_nonneg_left hLt hp0
      have m2 := mul_nonneg (by linarith : 0 ≤ 1 - (1 - a) * (1 + h ^ 2) / (2 * h ^ 2)) hL1
      linarith

/-- Scope: scalar inequality `s D (1-h) - D G_a(h) ≤ max 0 g(h)` with
`g(h) = (s(1-h) - G_a(h))/(3+h)`, valid for `0 ≤ D ≤ 1/(3+h)`, `s = 1 - a²`
(the nonpositive case is covered by the `max 0`). -/
theorem scalar_bound (a h D : ℝ) (_hh0 : 0 ≤ h) (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / (3 + h)) :
    (1 - a ^ 2) * D * (1 - h) - D * G a h ≤
      max 0 (((1 - a ^ 2) * (1 - h) - G a h) / (3 + h)) := by
  have e : (1 - a ^ 2) * D * (1 - h) - D * G a h = D * ((1 - a ^ 2) * (1 - h) - G a h) := by
    ring
  rw [e]
  rcases le_total 0 ((1 - a ^ 2) * (1 - h) - G a h) with hX | hX
  · refine le_trans ?_ (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right hD1 hX
    have e2 : 1 / (3 + h) * ((1 - a ^ 2) * (1 - h) - G a h) =
        ((1 - a ^ 2) * (1 - h) - G a h) / (3 + h) := by ring
    linarith
  · refine le_trans ?_ (le_max_left _ _)
    nlinarith

/-- Scope: combined consequence — the explicit mixture's payoff leaves at most
`max 0 g(h)` below the target `s D (1-h)`, for `0 ≤ d ≤ D ≤ 1/(3+h)`. -/
theorem source_increase_bound (a h D d : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hd : 0 ≤ d) (hdD : d ≤ D) (hD1 : D ≤ 1 / (3 + h)) :
    ∃ p t : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p * t + (1 - p) * 1 = a ∧
      (1 - a ^ 2) * D * (1 - h) - (p * L D d h t + (1 - p) * L D d h 1) ≤
        max 0 (((1 - a ^ 2) * (1 - h) - G a h) / (3 + h)) := by
  obtain ⟨p, t, hp0, hp1, ht0, ht1, hmean, hpay⟩ :=
    source_split a h D d ha0 ha1 hh0 hh1 hd hdD
  refine ⟨p, t, hp0, hp1, ht0, ht1, hmean, ?_⟩
  have hs := scalar_bound a h D hh0 (le_trans hd hdD) hD1
  linarith

end QSourceSplit

#print axioms QSourceSplit.G_eq_at_k
#print axioms QSourceSplit.sqrt_t0
#print axioms QSourceSplit.source_split
#print axioms QSourceSplit.scalar_bound
#print axioms QSourceSplit.source_increase_bound
