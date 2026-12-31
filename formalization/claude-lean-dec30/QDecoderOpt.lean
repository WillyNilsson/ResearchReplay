import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QDecoderOpt

/-- The decoder excess `-h(Ax+Bz)+2√(ABxz)` with `A=(1+c)/2`, `B=(1-c)/2`. -/
noncomputable def F (c h x z : ℝ) : ℝ :=
  -h * ((1 + c) / 2 * x + (1 - c) / 2 * z) + 2 * Real.sqrt ((1 + c) / 2 * ((1 - c) / 2) * x * z)

/-- The optimum `G_c(h)` with branch point `k_c = √((1-c)/(1+c))`. -/
noncomputable def G (c h : ℝ) : ℝ :=
  if h ≤ Real.sqrt ((1 - c) / (1 + c)) then Real.sqrt (1 - c ^ 2) - h
  else (1 - c) * (h⁻¹ - h) / 2

/-- Tangent-plane estimate (first branch), in square-root coordinates. -/
lemma branch1_bound (a b u v h : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (h1 : h ≤ 1)
    (hab2 : a ^ 2 + b ^ 2 = 1) (hba : b ≤ a) (hha : h * a ≤ b)
    (hu1 : u ^ 2 ≤ 1) (hv1 : v ^ 2 ≤ 1) :
    -h * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) + 2 * (a * b * u * v) ≤ 2 * a * b - h := by
  have t1 : 0 ≤ a * (b - h * a) * (1 - u ^ 2) :=
    mul_nonneg (mul_nonneg ha0 (by linarith)) (by linarith)
  have hhb : h * b ≤ a := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hb0]
  have t2 : 0 ≤ b * (a - h * b) * (1 - v ^ 2) :=
    mul_nonneg (mul_nonneg hb0 (by linarith)) (by linarith)
  have t3 : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha0 hb0) (sq_nonneg _)
  have e : h * (a ^ 2 + b ^ 2) = h := by rw [hab2, mul_one]
  nlinarith [t1, t2, t3, e]

/-- Completed-square estimate (second branch), with `w = h⁻¹`. -/
lemma branch2_bound (a b u v h w : ℝ) (hh : 0 < h) (hw : h * w = 1) (hhw : h ≤ w)
    (hv1 : v ^ 2 ≤ 1) :
    -h * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) + 2 * (a * b * u * v) ≤ b ^ 2 * (w - h) := by
  have eq : -h * (a ^ 2 * u ^ 2 + b ^ 2 * v ^ 2) + 2 * (a * b * u * v)
      = (w - h) * b ^ 2 * v ^ 2 - h * (a * u - b * v * w) ^ 2 := by
    linear_combination (w * b ^ 2 * v ^ 2 - 2 * a * b * u * v) * hw
  nlinarith [mul_nonneg hh.le (sq_nonneg (a * u - b * v * w)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hhw) (sq_nonneg b)) (sub_nonneg.mpr hv1)]

/-- Scope: for `0 ≤ c < 1`, `0 ≤ h ≤ 1`, the maximum of `F c h x z` over
`0 ≤ x, z ≤ 1` is exactly `G c h` (both branches, ties at `h = k_c`, and `c = 0`
included): an upper bound for all admissible `x, z`, and attainment. -/
theorem decoder_opt (c h : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (∀ x z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ 1 → F c h x z ≤ G c h) ∧
    (∃ x z : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧ F c h x z = G c h) := by
  have hcp : 0 < 1 + c := by linarith
  have hne : (1 + c) ≠ 0 := hcp.ne'
  obtain ⟨a, ha_def⟩ : ∃ a, a = Real.sqrt ((1 + c) / 2) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = Real.sqrt ((1 - c) / 2) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = (1 + c) / 2 := by rw [ha_def]; exact Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (1 - c) / 2 := by rw [hb_def]; exact Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := by rw [ha_def]; exact Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := by rw [hb_def]; exact Real.sqrt_nonneg _
  have ha_pos : 0 < a := by rw [ha_def]; exact Real.sqrt_pos.mpr (by linarith)
  have hab2 : a ^ 2 + b ^ 2 = 1 := by rw [ha2, hb2]; ring
  have hba : b ≤ a := by nlinarith [ha2, hb2, ha0, hb0]
  have hs1 : Real.sqrt (1 - c ^ 2) = 2 * a * b := by
    have e : 1 - c ^ 2 = (2 * a * b) ^ 2 := by
      calc 1 - c ^ 2 = 4 * ((1 + c) / 2) * ((1 - c) / 2) := by ring
      _ = 4 * a ^ 2 * b ^ 2 := by rw [ha2, hb2]
      _ = (2 * a * b) ^ 2 := by ring
    rw [e]
    exact Real.sqrt_sq (by have := mul_nonneg ha0 hb0; linarith)
  have hsq : ∀ x z : ℝ, 0 ≤ x → 0 ≤ z →
      Real.sqrt ((1 + c) / 2 * ((1 - c) / 2) * x * z) = a * b * Real.sqrt x * Real.sqrt z := by
    intro x z hx hz
    have e : (1 + c) / 2 * ((1 - c) / 2) * x * z = (a * b * Real.sqrt x * Real.sqrt z) ^ 2 := by
      calc (1 + c) / 2 * ((1 - c) / 2) * x * z
          = a ^ 2 * b ^ 2 * (Real.sqrt x) ^ 2 * (Real.sqrt z) ^ 2 := by
            rw [ha2, hb2, Real.sq_sqrt hx, Real.sq_sqrt hz]
      _ = (a * b * Real.sqrt x * Real.sqrt z) ^ 2 := by ring
    rw [e]
    exact Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg ha0 hb0) (Real.sqrt_nonneg x))
      (Real.sqrt_nonneg z))
  have hK0 : 0 ≤ (1 - c) / (1 + c) := div_nonneg (by linarith) (by linarith)
  have hKmul : (1 - c) / (1 + c) * (1 + c) = 1 - c := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
  by_cases hk : h ≤ Real.sqrt ((1 - c) / (1 + c))
  · have hh2 : h * h ≤ (1 - c) / (1 + c) := by
      have := mul_le_mul hk hk h0 (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hK0] at this
    have hh3 : h * h * (1 + c) ≤ 1 - c := by
      have := mul_le_mul_of_nonneg_right hh2 hcp.le
      rwa [hKmul] at this
    have hh4 : h * h * a ^ 2 ≤ b ^ 2 := by rw [ha2, hb2]; nlinarith
    have hha : h * a ≤ b := by nlinarith [mul_nonneg h0 ha0]
    constructor
    · intro x z hx hx1 hz hz1
      have key := branch1_bound a b (Real.sqrt x) (Real.sqrt z) h ha0 hb0 h1 hab2 hba hha
        (by rw [Real.sq_sqrt hx]; exact hx1) (by rw [Real.sq_sqrt hz]; exact hz1)
      rw [ha2, hb2, Real.sq_sqrt hx, Real.sq_sqrt hz] at key
      unfold F G
      rw [if_pos hk, hsq x z hx hz, hs1]
      linarith
    · refine ⟨1, 1, zero_le_one, le_refl _, zero_le_one, le_refl _, ?_⟩
      unfold F G
      rw [if_pos hk, hsq 1 1 zero_le_one zero_le_one, Real.sqrt_one, hs1]
      ring
  · push_neg at hk
    have hh : 0 < h := lt_of_le_of_lt (Real.sqrt_nonneg _) hk
    have hh2 : (1 - c) / (1 + c) < h * h := by
      have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hk
      rwa [Real.mul_self_sqrt hK0] at this
    have hh3 : 1 - c < h * h * (1 + c) := by
      have := mul_lt_mul_of_pos_right hh2 hcp
      rwa [hKmul] at this
    have hh4 : b ^ 2 < h * h * a ^ 2 := by rw [ha2, hb2]; nlinarith
    have hlt : b < h * a := by nlinarith [mul_nonneg h0 ha0]
    obtain ⟨w, hw_def⟩ : ∃ w, w = h⁻¹ := ⟨_, rfl⟩
    have hw : h * w = 1 := by rw [hw_def]; exact mul_inv_cancel₀ hh.ne'
    have hw0 : 0 < w := by rw [hw_def]; exact inv_pos.mpr hh
    have hhw : h ≤ w := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr h1)]
    have hG : G c h = b ^ 2 * (w - h) := by
      unfold G
      rw [if_neg (not_le.mpr hk), ← hw_def, hb2]
      ring
    constructor
    · intro x z hx hx1 hz hz1
      have key := branch2_bound a b (Real.sqrt x) (Real.sqrt z) h w hh hw hhw
        (by rw [Real.sq_sqrt hz]; exact hz1)
      rw [ha2, hb2, Real.sq_sqrt hx, Real.sq_sqrt hz] at key
      unfold F
      rw [hG, hsq x z hx hz, hb2]
      linarith
    · obtain ⟨r, hr_def⟩ : ∃ r, r = b * w * a⁻¹ := ⟨_, rfl⟩
      have har : a * r = b * w := by
        rw [hr_def, mul_comm a (b * w * a⁻¹), mul_assoc (b * w) a⁻¹ a,
          inv_mul_cancel₀ ha_pos.ne', mul_one]
      have hr0 : 0 ≤ r := by
        rw [hr_def]; exact mul_nonneg (mul_nonneg hb0 hw0.le) (inv_nonneg.mpr ha0)
      have harh : a * r * h = b := by
        rw [har, mul_assoc b w h, mul_comm w h, hw, mul_one]
      have hr1 : r ≤ 1 := by nlinarith [mul_pos hh ha_pos]
      refine ⟨r ^ 2, 1, sq_nonneg r, by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)],
        zero_le_one, le_refl _, ?_⟩
      rw [hG]
      unfold F
      rw [hsq _ _ (sq_nonneg r) zero_le_one, Real.sqrt_sq hr0, Real.sqrt_one, ← ha2, ← hb2]
      linear_combination (-h * (a * r + b * w) + 2 * b) * har - b ^ 2 * w * hw

end QDecoderOpt

#print axioms QDecoderOpt.decoder_opt
