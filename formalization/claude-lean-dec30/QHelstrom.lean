import QGameCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QHelstrom

open QGameCore

/-- The Helstrom value `D(w)`: square root of `((a-b)/2)^2 (1-w^2) + ((a+b)/2)^2 w^2`. -/
noncomputable def dd (a b w : ℝ) : ℝ :=
  Real.sqrt (((a-b)/2)^2*(1-w^2)+((a+b)/2)^2*w^2)

/-- For `x ∈ [0,1]`, `a (x - 1/2) ≤ |a|/2`. -/
theorem half_bound (a x : ℝ) (h0 : 0 ≤ x) (h1 : 0 ≤ 1 - x) : a*(x-1/2) ≤ |a| / 2 := by
  have hx' : |x-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc a*(x-1/2) ≤ |a*(x-1/2)| := le_abs_self _
    _ = |a| * |x-1/2| := abs_mul _ _
    _ ≤ |a| * (1/2) := mul_le_mul_of_nonneg_left hx' (abs_nonneg a)
    _ = |a| / 2 := by ring

/-- Key determinant inequality when `a*b < 0`. -/
theorem key (a b w x y c : ℝ) (hab : a*b < 0) (h1 : Pos x y c)
    (h2 : Pos (1-x) (1-y) (w-c)) :
    (-a*b)*w^2 ≤ (a*x-b*(1-y))*(a*(1-x)-b*y) := by
  obtain ⟨hx, hy, hc⟩ := h1
  obtain ⟨hx', hy', he⟩ := h2
  have hce : c^2*(w-c)^2 ≤ (x*y)*((1-x)*(1-y)) :=
    mul_le_mul hc he (sq_nonneg _) (mul_nonneg hx hy)
  have hU : 0 ≤ a^2*(x*(1-x)) + b^2*(y*(1-y)) :=
    add_nonneg (mul_nonneg (sq_nonneg a) (mul_nonneg hx hx'))
      (mul_nonneg (sq_nonneg b) (mul_nonneg hy hy'))
  have hsq : (-2*a*b*c*(w-c))^2 ≤ (a^2*(x*(1-x)) + b^2*(y*(1-y)))^2 := by
    have e1 : (-2*a*b*c*(w-c))^2 = 4*(a^2*b^2)*(c^2*(w-c)^2) := by ring
    have e2 : (a^2*(x*(1-x)) + b^2*(y*(1-y)))^2
        = (a^2*(x*(1-x)) - b^2*(y*(1-y)))^2 + 4*(a^2*b^2)*((x*y)*((1-x)*(1-y))) := by ring
    rw [e1, e2]
    have h4 : 0 ≤ 4*(a^2*b^2) := by
      have := mul_nonneg (sq_nonneg a) (sq_nonneg b)
      linarith
    have := mul_le_mul_of_nonneg_left hce h4
    nlinarith [sq_nonneg (a^2*(x*(1-x)) - b^2*(y*(1-y)))]
  have hcross : -2*a*b*c*(w-c) ≤ a^2*(x*(1-x)) + b^2*(y*(1-y)) := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [mul_pos (sub_pos.mpr hcon) (sub_pos.mpr hcon),
      mul_nonneg hU (le_of_lt (sub_pos.mpr hcon))]
  have hk : 0 ≤ -a*b := by linarith
  have h3 := mul_le_mul_of_nonneg_left hc hk
  have h4 := mul_le_mul_of_nonneg_left he hk
  nlinarith [hcross, h3, h4]

/-- Scope: upper bound for every feasible triple (x,y,c); no hypothesis on w needed. -/
theorem upper (a b w x y c : ℝ) (h1 : Pos x y c) (h2 : Pos (1-x) (1-y) (w-c)) :
    a*(x-1/2)+b*(y-1/2) ≤ max (|a+b| / 2) (dd a b w) := by
  by_cases hab : a*b < 0
  · have hk := key a b w x y c hab h1 h2
    have hS2 : (a*(x-1/2)+b*(y-1/2))^2 ≤ ((a-b)/2)^2*(1-w^2)+((a+b)/2)^2*w^2 := by
      nlinarith [hk]
    have hdd : a*(x-1/2)+b*(y-1/2) ≤ dd a b w := by
      calc a*(x-1/2)+b*(y-1/2) ≤ |a*(x-1/2)+b*(y-1/2)| := le_abs_self _
        _ = Real.sqrt ((a*(x-1/2)+b*(y-1/2))^2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (((a-b)/2)^2*(1-w^2)+((a+b)/2)^2*w^2) := Real.sqrt_le_sqrt hS2
        _ = dd a b w := rfl
    exact le_trans hdd (le_max_right _ _)
  · have h1c := h1
    have h2c := h2
    obtain ⟨hx, hy, _⟩ := h1c
    obtain ⟨hx', hy', _⟩ := h2c
    have hab' : 0 ≤ a*b := not_lt.mp hab
    have hm : |a| * |b| = a*b := by rw [← abs_mul]; exact abs_of_nonneg hab'
    have hsq : (|a| + |b|)^2 = |a+b|^2 := by
      have e : (|a| + |b|)^2 = |a|^2 + |b|^2 + 2*(|a| * |b|) := by ring
      rw [e, hm, sq_abs a, sq_abs b, sq_abs (a+b)]
      ring
    have hle : |a| + |b| ≤ |a+b| := by
      by_contra hcon
      have hcon := not_le.mp hcon
      nlinarith [mul_pos (sub_pos.mpr hcon) (sub_pos.mpr hcon),
        mul_nonneg (abs_nonneg (a+b)) (le_of_lt (sub_pos.mpr hcon))]
    have ha := half_bound a x hx hx'
    have hb := half_bound b y hy hy'
    exact le_trans (by linarith : a*(x-1/2)+b*(y-1/2) ≤ |a+b| / 2) (le_max_left _ _)

/-- A feasible triple achieving at least the claimed maximum. -/
theorem attained_ge (a b w : ℝ) (hw : |w| ≤ 1) :
    ∃ x y c : ℝ, Pos x y c ∧ Pos (1-x) (1-y) (w-c) ∧
      max (|a+b| / 2) (dd a b w) ≤ a*(x-1/2)+b*(y-1/2) := by
  have hw2 : w^2 ≤ 1 := by
    have h0 := abs_nonneg w
    have e := sq_abs w
    nlinarith
  have h1w : 0 ≤ 1 - w^2 := by linarith
  by_cases hd : dd a b w ≤ |a+b| / 2
  · rcases le_total 0 (a+b) with h | h
    · have habs : |a+b| = a+b := abs_of_nonneg h
      refine ⟨1, 1, w, ?_, ?_, ?_⟩
      · unfold Pos
        exact ⟨by norm_num, by norm_num, by nlinarith⟩
      · unfold Pos
        exact ⟨by norm_num, by norm_num, by norm_num⟩
      · exact max_le (by linarith [habs]) (by linarith [habs, hd])
    · have habs : |a+b| = -(a+b) := abs_of_nonpos h
      refine ⟨0, 0, 0, ?_, ?_, ?_⟩
      · unfold Pos
        exact ⟨by norm_num, by norm_num, by norm_num⟩
      · unfold Pos
        exact ⟨by norm_num, by norm_num, by nlinarith [hw2]⟩
      · exact max_le (by linarith [habs]) (by linarith [habs, hd])
  · have hd := not_le.mp hd
    obtain ⟨D, hDdef⟩ : ∃ D, D = dd a b w := ⟨_, rfl⟩
    rw [← hDdef] at hd
    have hI : 0 ≤ ((a-b)/2)^2*(1-w^2)+((a+b)/2)^2*w^2 :=
      add_nonneg (mul_nonneg (sq_nonneg _) h1w) (mul_nonneg (sq_nonneg _) (sq_nonneg w))
    have hD2 : D^2 = ((a-b)/2)^2*(1-w^2)+((a+b)/2)^2*w^2 := by
      rw [hDdef]
      exact Real.sq_sqrt hI
    have hD : 0 < D := by
      have := abs_nonneg (a+b)
      linarith
    have h2D : (2*D) ≠ 0 := ne_of_gt (by linarith)
    obtain ⟨p, hp⟩ : ∃ p, p = (a+(2*w^2-1)*b)/(2*D) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = (b+(2*w^2-1)*a)/(2*D) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (a+b)/(2*D) := ⟨_, rfl⟩
    have hp' : p*(2*D) = a+(2*w^2-1)*b := by
      rw [hp, div_mul_eq_mul_div, mul_div_assoc, div_self h2D, mul_one]
    have hq' : q*(2*D) = b+(2*w^2-1)*a := by
      rw [hq, div_mul_eq_mul_div, mul_div_assoc, div_self h2D, mul_one]
    have hr' : r*(2*D) = a+b := by
      rw [hr, div_mul_eq_mul_div, mul_div_assoc, div_self h2D, mul_one]
    have hb2 : 0 ≤ b^2*w^2*(1-w^2) := mul_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg w)) h1w
    have ha2 : 0 ≤ a^2*w^2*(1-w^2) := mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg w)) h1w
    have hpI : (p^2-1)*(4*D^2) = -(4*(b^2*w^2*(1-w^2))) := by
      have e : (p*(2*D))^2 = (a+(2*w^2-1)*b)^2 := by rw [hp']
      linear_combination e - 4*hD2
    have hqI : (q^2-1)*(4*D^2) = -(4*(a^2*w^2*(1-w^2))) := by
      have e : (q*(2*D))^2 = (b+(2*w^2-1)*a)^2 := by rw [hq']
      linear_combination e - 4*hD2
    have hp1 : p^2 ≤ 1 := by
      by_contra hc
      have hc := not_le.mp hc
      have := mul_pos (sub_pos.mpr hc) (pow_pos hD 2)
      nlinarith
    have hq1 : q^2 ≤ 1 := by
      by_contra hc
      have hc := not_le.mp hc
      have := mul_pos (sub_pos.mpr hc) (pow_pos hD 2)
      nlinarith
    have hpl : p ≤ 1 := by nlinarith
    have hpg : -1 ≤ p := by nlinarith
    have hql : q ≤ 1 := by nlinarith
    have hqg : -1 ≤ q := by nlinarith
    have hE : ((1+p)*(1+q) - w^2*(1+r)^2)*(4*D^2) = 0 := by
      linear_combination (2*D+2*D*q)*hp' + (2*D+(a+(2*w^2-1)*b))*hq'
        - w^2*(4*D+2*D*r+a+b)*hr' + 4*(1-w^2)*hD2
    have hE' : ((1-p)*(1-q) - w^2*(1-r)^2)*(4*D^2) = 0 := by
      linear_combination -(2*D-2*D*q)*hp' - (2*D-(a+(2*w^2-1)*b))*hq'
        + w^2*(4*D-2*D*r-(a+b))*hr' + 4*(1-w^2)*hD2
    have h4D : (4*D^2) ≠ 0 := ne_of_gt (by have := pow_pos hD 2; linarith)
    have hE0 := (mul_eq_zero.mp hE).resolve_right h4D
    have hE0' := (mul_eq_zero.mp hE').resolve_right h4D
    have hv : (a*p + b*q - 2*D)*(2*D) = 0 := by
      linear_combination a*hp' + b*hq' - 4*hD2
    have hv0 := (mul_eq_zero.mp hv).resolve_right h2D
    refine ⟨(1+p)/2, (1+q)/2, w*(1+r)/2, ?_, ?_, ?_⟩
    · unfold Pos
      exact ⟨by linarith, by linarith, by nlinarith [hE0]⟩
    · unfold Pos
      exact ⟨by linarith, by linarith, by nlinarith [hE0']⟩
    · rw [← hDdef]
      exact max_le (by linarith) (by nlinarith [hv0])

/-- Scope: explicit attainment of the maximum for |w| ≤ 1. -/
theorem attained (a b w : ℝ) (hw : |w| ≤ 1) :
    ∃ x y c : ℝ, Pos x y c ∧ Pos (1-x) (1-y) (w-c) ∧
      a*(x-1/2)+b*(y-1/2) = max (|a+b| / 2) (dd a b w) := by
  obtain ⟨x, y, c, h1, h2, hge⟩ := attained_ge a b w hw
  exact ⟨x, y, c, h1, h2, le_antisymm (upper a b w x y c h1 h2) hge⟩

/-- Scope: the two-outcome Helstrom/Gram optimization: the exact maximum of
`a(x-1/2)+b(y-1/2)` over feasible `(x,y,c)` is `max (|a+b|/2) (dd a b w)` for |w| ≤ 1. -/
theorem helstrom (a b w : ℝ) (hw : |w| ≤ 1) :
    IsGreatest {t : ℝ | ∃ x y c : ℝ, Pos x y c ∧ Pos (1-x) (1-y) (w-c) ∧
      t = a*(x-1/2)+b*(y-1/2)} (max (|a+b| / 2) (dd a b w)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, c, h1, h2, he⟩ := attained a b w hw
    exact ⟨x, y, c, h1, h2, he.symm⟩
  · rintro t ⟨x, y, c, h1, h2, rfl⟩
    exact upper a b w x y c h1 h2

end QHelstrom

#print axioms QHelstrom.upper
#print axioms QHelstrom.attained
#print axioms QHelstrom.helstrom
