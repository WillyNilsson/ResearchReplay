import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QGameCore
import QDecoderOpt

namespace QGameTriplesUpper

/-- From `w^2 ≤ s^2` with `0 ≤ s` get `|w| ≤ s`, in two-sided form. -/
lemma sq_bound {w s : ℝ} (hs : 0 ≤ s) (h : w ^ 2 ≤ s ^ 2) : w ≤ s ∧ -s ≤ w := by
  constructor
  · by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  · by_contra hc
    have hc' := not_le.mp hc
    nlinarith

/-- Scope: for any Gram law on `Fin 3` with overlap `c`, `0 ≤ c < 1`, `0 ≤ h ≤ 1`,
the excess of the canonical three-label score over `1+h` is at most `G c h`. -/
theorem triples_upper (c h : ℝ) (P Q H : Fin 3 → ℝ) (hL : QGameCore.Law c P Q H)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    P 0 + Q 1 + (1 + h) / 2 * (P 2 + Q 2) - (1 + h) ≤ QDecoderOpt.G c h := by
  unfold QGameCore.Law at hL
  obtain ⟨hpos, hP, hQ, hH⟩ := hL
  rw [Fin.sum_univ_three] at hP hQ hH
  have p0 := hpos 0
  have p1 := hpos 1
  have p2 := hpos 2
  unfold QGameCore.Pos at p0 p1 p2
  obtain ⟨hP0, hQ0, hb0⟩ := p0
  obtain ⟨hP1, hQ1, hb1⟩ := p1
  obtain ⟨hP2, hQ2, hb2⟩ := p2
  have hswap : QGameCore.Pos (Q 1) (P 1) (H 1) := by
    unfold QGameCore.Pos
    exact ⟨hQ1, hP1, by rw [mul_comm]; exact hb1⟩
  have hs := QGameCore.pos_add (hpos 0) hswap
  unfold QGameCore.Pos at hs
  obtain ⟨_, _, hzz⟩ := hs
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (P 0 + Q 1) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (Q 0 + P 1) / 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = H 0 + H 1 := ⟨_, rfl⟩
  have hz4 : z ^ 2 ≤ 4 * x * y := by
    have e : 4 * x * y = (P 0 + Q 1) * (Q 0 + P 1) := by rw [hx, hy]; ring
    rw [e, hz]; exact hzz
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  have hzxy := sq_bound (add_nonneg hx0 hy0)
    (by nlinarith [sq_nonneg (x - y)] : z ^ 2 ≤ (x + y) ^ 2)
  have hs0 : 0 ≤ (P 2 + Q 2) / 2 := by linarith
  have h3 := sq_bound hs0
    (by nlinarith [sq_nonneg (P 2 - Q 2)] : H 2 ^ 2 ≤ ((P 2 + Q 2) / 2) ^ 2)
  have hH2 : H 2 = c - z := by rw [hz]; linarith
  have hS : (P 2 + Q 2) / 2 = 1 - x - y := by rw [hx, hy]; linarith
  rw [hH2, hS] at h3
  obtain ⟨h3a, h3b⟩ := h3
  obtain ⟨hza, hzb⟩ := hzxy
  have hcp : 0 < 1 + c := by linarith
  have hcm : 0 < 1 - c := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (x + y + z) / (1 + c) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (x + y - z) / (1 - c) := ⟨_, rfl⟩
  have eu : u * (1 + c) = x + y + z := (eq_div_iff hcp.ne').mp hu
  have ev : v * (1 - c) = x + y - z := (eq_div_iff hcm.ne').mp hv
  have hu0 : 0 ≤ u := by rw [hu]; exact div_nonneg (by linarith) hcp.le
  have hv0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith) hcm.le
  have hu1 : u ≤ 1 := by
    by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  have hv1 : v ≤ 1 := by
    by_contra hc
    have hc' := not_le.mp hc
    nlinarith
  have key := (QDecoderOpt.decoder_opt c h hc0 hc1 h0 h1).1 u v hu0 hu1 hv0 hv1
  unfold QDecoderOpt.F at key
  have eA : (1 + c) / 2 * u + (1 - c) / 2 * v = x + y := by
    linear_combination (eu + ev) / 2
  have eP : (1 + c) / 2 * ((1 - c) / 2) * u * v = ((x + y) ^ 2 - z ^ 2) / 4 := by
    linear_combination (v * (1 - c) * eu + (x + y + z) * ev) / 4
  have hA' : -h * ((1 + c) / 2 * u + (1 - c) / 2 * v) = -h * (x + y) := by rw [eA]
  have hsq : x - y ≤ 2 * Real.sqrt ((1 + c) / 2 * ((1 - c) / 2) * u * v) := by
    rw [eP]
    have k1 : ((x - y) / 2) ^ 2 ≤ ((x + y) ^ 2 - z ^ 2) / 4 := by nlinarith
    have k2 := Real.sqrt_le_sqrt k1
    rw [Real.sqrt_sq_eq_abs] at k2
    linarith [le_abs_self ((x - y) / 2)]
  have eL : P 0 + Q 1 + (1 + h) / 2 * (P 2 + Q 2) - (1 + h) = (x - y) - h * (x + y) := by
    have eP2 : P 2 = 1 - P 0 - P 1 := by linarith
    have eQ2 : Q 2 = 1 - Q 0 - Q 1 := by linarith
    rw [hx, hy, eP2, eQ2]; ring
  rw [eL]
  linarith [key, hA', hsq]

/-- First-party weights `f = (1,0,(1+h)/2)/(3+h)`. -/
noncomputable def fw (h : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 1 / (3 + h) else if i = 1 then 0 else (1 + h) / 2 / (3 + h)

/-- Second-party weights `g = (0,1,(1+h)/2)/(3+h)`. -/
noncomputable def gw (h : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 1 / (3 + h) else (1 + h) / 2 / (3 + h)

lemma ne10 : (1 : Fin 3) ≠ 0 := by decide
lemma ne20 : (2 : Fin 3) ≠ 0 := by decide
lemma ne21 : (2 : Fin 3) ≠ 1 := by decide

lemma fw0 (h : ℝ) : fw h 0 = 1 / (3 + h) := by unfold fw; rw [if_pos rfl]
lemma fw1 (h : ℝ) : fw h 1 = 0 := by unfold fw; rw [if_neg ne10, if_pos rfl]
lemma fw2 (h : ℝ) : fw h 2 = (1 + h) / 2 / (3 + h) := by
  unfold fw; rw [if_neg ne20, if_neg ne21]
lemma gw0 (h : ℝ) : gw h 0 = 0 := by unfold gw; rw [if_pos rfl]
lemma gw1 (h : ℝ) : gw h 1 = 1 / (3 + h) := by unfold gw; rw [if_neg ne10, if_pos rfl]
lemma gw2 (h : ℝ) : gw h 2 = (1 + h) / 2 / (3 + h) := by
  unfold gw; rw [if_neg ne20, if_neg ne21]

/-- Scope: packaged score bound on `Fin 3` with the canonical weights `f, g`:
score ≤ `(1 + h + G c h)/(3+h)` for every Gram law with overlap `c`. -/
theorem triples_score_upper (c h : ℝ) (P Q H : Fin 3 → ℝ) (hL : QGameCore.Law c P Q H)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    QGameCore.score (fw h) (gw h) P Q ≤ (1 + h + QDecoderOpt.G c h) / (3 + h) := by
  have main := triples_upper c h P Q H hL hc0 hc1 h0 h1
  have E : QGameCore.score (fw h) (gw h) P Q
      = (P 0 + Q 1 + (1 + h) / 2 * (P 2 + Q 2)) / (3 + h) := by
    unfold QGameCore.score
    rw [Fin.sum_univ_three, fw0, fw1, fw2, gw0, gw1, gw2]
    ring
  rw [E]
  generalize QDecoderOpt.G c h = g at main ⊢
  have h3 : 0 < 3 + h := by linarith
  have k : (1 + h + g) / (3 + h) - (P 0 + Q 1 + (1 + h) / 2 * (P 2 + Q 2)) / (3 + h)
      = (1 + h + g - (P 0 + Q 1 + (1 + h) / 2 * (P 2 + Q 2))) / (3 + h) := by ring
  have k2 : 0 ≤ (1 + h + g - (P 0 + Q 1 + (1 + h) / 2 * (P 2 + Q 2))) / (3 + h) :=
    div_nonneg (by linarith) h3.le
  linarith

end QGameTriplesUpper

#print axioms QGameTriplesUpper.triples_upper
#print axioms QGameTriplesUpper.triples_score_upper
