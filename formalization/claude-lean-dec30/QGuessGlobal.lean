import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QGuessGlobal

/-- k = √21 -/
noncomputable def k : ℝ := Real.sqrt 21

/-- The claimed global maximum z = (33 - 7√21)/72. -/
noncomputable def z : ℝ := (33 - 7 * k) / 72

/-- Second branch of g(a,h) from binary.tex:
g(a,h) = (1-a)(1-h)((1+2a)h-1) / (2h(3+h)). -/
noncomputable def g (a h : ℝ) : ℝ :=
  (1 - a) * (1 - h) * ((1 + 2 * a) * h - 1) / (2 * h * (3 + h))

/-- Upper envelope in a for fixed h: m(h) = (1-h)(3h-1)²/(16h²(3+h)). -/
noncomputable def m (h : ℝ) : ℝ :=
  (1 - h) * (3 * h - 1) ^ 2 / (16 * h ^ 2 * (3 + h))

lemma k_sq : k ^ 2 = 21 := Real.sq_sqrt (by norm_num)

lemma k_nonneg : 0 ≤ k := Real.sqrt_nonneg _

lemma k_bounds : 9 / 2 < k ∧ k < 23 / 5 := by
  have h1 := k_sq
  have h2 := k_nonneg
  constructor <;> nlinarith

lemma z_pos : 0 < z := by
  unfold z
  apply div_pos
  · linarith [k_bounds.2]
  · norm_num

lemma D_pos (h : ℝ) (hh : 0 < h) : 0 < 16 * h ^ 2 * (3 + h) :=
  mul_pos (mul_pos (by norm_num) (pow_pos hh 2)) (by linarith)

lemma g_mul (a h : ℝ) (hh : 0 < h) :
    g a h * (16 * h ^ 2 * (3 + h)) =
      (1 - h) * (3 * h - 1) ^ 2 - (1 - h) * (4 * h * a - (1 + h)) ^ 2 := by
  have hpos : 0 < 2 * h * (3 + h) := mul_pos (by linarith) (by linarith)
  have h1 : g a h * (2 * h * (3 + h)) = (1 - a) * (1 - h) * ((1 + 2 * a) * h - 1) := by
    unfold g
    exact div_mul_cancel₀ _ hpos.ne'
  calc g a h * (16 * h ^ 2 * (3 + h)) = g a h * (2 * h * (3 + h)) * (8 * h) := by ring
    _ = _ := by rw [h1]; ring

lemma m_mul (h : ℝ) (hh : 0 < h) :
    m h * (16 * h ^ 2 * (3 + h)) = (1 - h) * (3 * h - 1) ^ 2 := by
  unfold m
  exact div_mul_cancel₀ _ (D_pos h hh).ne'

/-- Certificate 1: 16h²(3+h)(m(h) - g(a,h)) = (1-h)(4ha-(1+h))². -/
theorem identity1 (a h : ℝ) (hh : 0 < h) :
    16 * h ^ 2 * (3 + h) * (m h - g a h) = (1 - h) * (4 * h * a - (1 + h)) ^ 2 := by
  linear_combination (m_mul h hh) - (g_mul a h hh)

/-- Certificate 2: 144h²(3+h)(z - m(h)) = (7h-k)²((3-2k/7)h - 3/7). -/
theorem identity2 (h : ℝ) (hh : 0 < h) :
    144 * h ^ 2 * (3 + h) * (z - m h) = (7 * h - k) ^ 2 * ((3 - 2 * k / 7) * h - 3 / 7) := by
  have hm := m_mul h hh
  unfold z
  linear_combination (-9) * hm - ((3 - 2 * k / 7) * h - 3 / 7 + 4 * h ^ 2) * k_sq

lemma c_pos (h : ℝ) (hs : 1 / 3 < h) : 0 < (3 - 2 * k / 7) * h - 3 / 7 := by
  have hα : 11 / 7 < 3 - 2 * k / 7 := by linarith [k_bounds.2]
  have := mul_lt_mul'' hα hs (by norm_num) (by norm_num)
  linarith

lemma g_nonpos_small (a h : ℝ) (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hh : 0 < h) (hs : h ≤ 1 / 3) :
    g a h ≤ 0 := by
  have hpos : 0 < 2 * h * (3 + h) := mul_pos (by linarith) (by linarith)
  have h1 : g a h * (2 * h * (3 + h)) = (1 - a) * (1 - h) * ((1 + 2 * a) * h - 1) := by
    unfold g
    exact div_mul_cancel₀ _ hpos.ne'
  have hlin : (1 + 2 * a) * h - 1 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right ha1 hh.le]
  have hnum : (1 - a) * (1 - h) * ((1 + 2 * a) * h - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) hlin
  by_contra hc
  have hc' := not_le.mp hc
  have := mul_pos hc' hpos
  linarith

lemma chain (a h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hs : 1 / 3 < h) :
    g a h ≤ m h ∧ m h ≤ z := by
  have hD := D_pos h hh
  have hD' : 0 < 144 * h ^ 2 * (3 + h) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hh 2)) (by linarith)
  have i1 := identity1 a h hh
  have i2 := identity2 h hh
  have r1 : 0 ≤ (1 - h) * (4 * h * a - (1 + h)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have r2 : 0 ≤ (7 * h - k) ^ 2 * ((3 - 2 * k / 7) * h - 3 / 7) :=
    mul_nonneg (sq_nonneg _) (c_pos h hs).le
  constructor
  · by_contra hc
    have hc' := not_le.mp hc
    have : 16 * h ^ 2 * (3 + h) * (m h - g a h) < 0 := mul_neg_of_pos_of_neg hD (by linarith)
    linarith
  · by_contra hc
    have hc' := not_le.mp hc
    have : 144 * h ^ 2 * (3 + h) * (z - m h) < 0 := mul_neg_of_pos_of_neg hD' (by linarith)
    linarith

lemma attain : g ((3 + k) / 12) (k / 7) = z := by
  have hh : 0 < k / 7 := by linarith [k_bounds.1]
  have hD := D_pos (k / 7) hh
  have hD' : 0 < 144 * (k / 7) ^ 2 * (3 + k / 7) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hh 2)) (by linarith)
  have i1 := identity1 ((3 + k) / 12) (k / 7) hh
  have i2 := identity2 (k / 7) hh
  have e : 4 * (k / 7) * ((3 + k) / 12) - (1 + k / 7) = 0 := by
    linear_combination k_sq / 21
  have z1 : (1 - k / 7) * (4 * (k / 7) * ((3 + k) / 12) - (1 + k / 7)) ^ 2 = 0 := by
    rw [e]; ring
  have z2 : (7 * (k / 7) - k) ^ 2 * ((3 - 2 * k / 7) * (k / 7) - 3 / 7) = 0 := by ring
  have h0 := i1.trans z1
  have h0' := i2.trans z2
  have emg := (mul_eq_zero.mp h0).resolve_left hD.ne'
  have ezm := (mul_eq_zero.mp h0').resolve_left hD'.ne'
  linarith

lemma feasible :
    0 < (3 + k) / 12 ∧ (3 + k) / 12 < 1 ∧ 0 < k / 7 ∧ k / 7 < 1 ∧
      (1 - (3 + k) / 12) / (1 + (3 + k) / 12) ≤ (k / 7) ^ 2 := by
  have hb := k_bounds
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hsq : (k / 7) ^ 2 = 3 / 7 := by rw [div_pow, k_sq]; norm_num
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 + (3 + k) / 12), hsq]
  linarith

/-- Scope: the scalar optimization of the second branch
g(a,h) = (1-a)(1-h)((1+2a)h-1)/(2h(3+h)) over 0 ≤ a ≤ 1, 0 < h ≤ 1
(no branch condition imposed). Its global maximum is z = (33-7√21)/72 > 0,
attained exactly at h = √21/7, a = (3+√21)/12; this point is interior,
and satisfies the branch condition (1-a)/(1+a) ≤ h².
This does not formalize the decoder reduction of the paper. -/
theorem global_sup :
    (∀ a h : ℝ, 0 ≤ a → a ≤ 1 → 0 < h → h ≤ 1 → g a h ≤ z) ∧
    (∀ a h : ℝ, 0 ≤ a → a ≤ 1 → 0 < h → h ≤ 1 →
      (g a h = z ↔ h = k / 7 ∧ a = (3 + k) / 12)) ∧
    (0 < (3 + k) / 12 ∧ (3 + k) / 12 < 1 ∧ 0 < k / 7 ∧ k / 7 < 1 ∧
      (1 - (3 + k) / 12) / (1 + (3 + k) / 12) ≤ (k / 7) ^ 2) ∧
    g ((3 + k) / 12) (k / 7) = z ∧ 0 < z := by
  refine ⟨?_, ?_, feasible, attain, z_pos⟩
  · intro a h ha0 ha1 hh0 hh1
    by_cases hs : h ≤ 1 / 3
    · have := g_nonpos_small a h ha0 ha1 hh0 hs
      linarith [z_pos]
    · have hs' := not_le.mp hs
      obtain ⟨h1, h2⟩ := chain a h hh0 hh1 hs'
      linarith
  · intro a h ha0 ha1 hh0 hh1
    constructor
    · intro heq
      by_cases hs0 : h ≤ 1 / 3
      · exfalso
        have := g_nonpos_small a h ha0 ha1 hh0 hs0
        linarith [z_pos]
      · have hs := not_le.mp hs0
        obtain ⟨h1, h2⟩ := chain a h hh0 hh1 hs
        have emg : m h - g a h = 0 := by linarith
        have ezm : z - m h = 0 := by linarith
        have i2 := identity2 h hh0
        rw [ezm, mul_zero] at i2
        have hc := c_pos h hs
        have hsq : (7 * h - k) ^ 2 = 0 := (mul_eq_zero.mp i2.symm).resolve_right hc.ne'
        have h7 : 7 * h - k = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
        have hhk : h = k / 7 := by linarith
        have hlt : h < 1 := by rw [hhk]; linarith [k_bounds.2]
        have i1 := identity1 a h hh0
        rw [emg, mul_zero] at i1
        have hsq2 : (4 * h * a - (1 + h)) ^ 2 = 0 :=
          (mul_eq_zero.mp i1.symm).resolve_left (sub_pos.mpr hlt).ne'
        have e1 : 4 * h * a - (1 + h) = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq2
        refine ⟨hhk, ?_⟩
        have e3 : 4 * k * a = 7 + k := by
          linear_combination 7 * e1 + (1 - 4 * a) * h7
        linear_combination (k * e3 - 4 * a * k_sq + k_sq) / 84
    · rintro ⟨rfl, rfl⟩
      exact attain

end QGuessGlobal

#print axioms QGuessGlobal.global_sup
#print axioms QGuessGlobal.identity1
#print axioms QGuessGlobal.identity2
