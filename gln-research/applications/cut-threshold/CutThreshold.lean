import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scalar estimates for Section 3 of "When do cuts determine tensor conversion rates?"
These deal with normalized limiting configurations. They do not prove
compactness, stationarity, the comparison principle or the network theorem. -/
set_option autoImplicit false
noncomputable section
namespace CutThreshold

def envelope (c z : ℝ) : ℝ := Real.sqrt ((c-1)^2 + 4*c*(1-z^2))

theorem squareGap (c l z : ℝ) :
    (c-1+l*(1-z))^2 - ((c-1)^2 + 4*c*(1-z^2)) =
      (1-z)*(2*(l*(c-1)-4*c) + (l^2+4*c)*(1-z)) := by ring

/-- Two escaping tips. The first-order factor gives the inclusive threshold. -/
theorem envelope_le {c l z : ℝ} (hc : 1 ≤ c) (hl : 1 ≤ l)
    (ht : 4*c ≤ l*(c-1)) (hz : z ≤ 1) :
    envelope c z ≤ c-1+l*(1-z) := by
  have hc' : 0 ≤ c := by linarith
  have h1 := sub_nonneg.mpr hz
  have h2 : 0 ≤ l^2+4*c := by linarith [sq_nonneg l]
  have h3 : 0 ≤ 2*(l*(c-1)-4*c) := by linarith
  unfold envelope
  apply (Real.sqrt_le_iff).mpr
  exact ⟨add_nonneg (by linarith) (mul_nonneg (by linarith) h1),
    sub_nonneg.mp ((squareGap c l z).symm ▸
      mul_nonneg h1 (add_nonneg h3 (mul_nonneg h2 h1)))⟩

/-- Sharpness from an explicit direction, including c=1. -/
theorem lower_witness {c l : ℝ} (hc : 1 ≤ c)
    (ht : l*(c-1) < 4*c) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ c-1+l*(1-z) < envelope c z := by
  let a := 4*c-l*(c-1)
  let b := l^2+4*c
  have ha : 0 < a := sub_pos.mpr ht
  have hb : 0 < b := by unfold b; linarith [sq_nonneg l]
  have hab : 0 < a+b := add_pos ha hb
  let t := a/(a+b)
  have ht0 : 0 < t := div_pos ha hab
  have ht1 : t < 1 := (div_lt_iff₀ hab).mpr (by linarith)
  have hta : (a+b)*t = a := by
    unfold t
    field_simp
  have hgap : (l^2+4*c)*(1-(1-t)) < 2*(4*c-l*(c-1)) := by
    change b*(1-(1-t)) < 2*a
    linarith only [hta, ha, mul_pos ha ht0]
  have hn : (1-(1-t))*(2*(l*(c-1)-4*c)+(l^2+4*c)*(1-(1-t))) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [← squareGap] at hn
  refine ⟨1-t, by linarith, by linarith, ?_⟩
  have hpos : 0 ≤ (c-1)^2+4*c*(1-(1-t)^2) := by
    linarith only [hn, sq_nonneg (c-1+l*(1-(1-t)))]
  unfold envelope
  nlinarith only [hn, Real.sq_sqrt hpos, Real.sqrt_nonneg ((c-1)^2+4*c*(1-(1-t)^2))]

theorem exact_threshold {c l : ℝ} (hc : 1 ≤ c) (hl : 1 ≤ l) :
    (∀ z : ℝ, 0 < z → z < 1 → envelope c z ≤ c-1+l*(1-z)) ↔
      4*c ≤ l*(c-1) := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨z, hz, hz', hbad⟩ := lower_witness hc hlt
    exact (hbad.not_ge (h z hz hz'))
  · exact fun h _ _ hz => envelope_le hc hl h hz.le

/-- Weighted inequality with the denominator cleared. -/
theorem weighted_square (c a b : ℝ) :
    (c-1)*(a+b)^2 ≤ c*(c-1)*a^2+c*b^2 := by
  linarith only [sq_nonneg ((c-1)*a-b)]

theorem one_bounded {c l E U V : ℝ} (hc : 1 < c)
    (ht : 4*c ≤ l*(c-1)) (hE : 0 ≤ E)
    (htri : (c-1)*V ≤ c*(c-1)*U+c*E) :
    V ≤ c*U+(l-1)*E := by
  have hh : c ≤ (c-1)*(l-1) := by linarith
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hc)).mp
  linarith only [htri, mul_le_mul_of_nonneg_right hh hE]

/-- Scalar form of the other endpoint case with normalized height h. -/
theorem same_endpoint {l z h : ℝ} (hl : 4 ≤ l) (hz : z ≤ 1)
    (hs : z^2+h^2 = 1) : 2*h^2 ≤ l*(1-z) := by
  linarith only [hs, sq_nonneg (1-z),
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hz)]

#print axioms squareGap
#print axioms envelope_le
#print axioms lower_witness
#print axioms exact_threshold
#print axioms weighted_square
#print axioms one_bounded
#print axioms same_endpoint
end CutThreshold
