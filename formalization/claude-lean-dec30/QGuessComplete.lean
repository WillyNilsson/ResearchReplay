import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QGuessFixed
import QGuessGlobal

/-!
# QGuessComplete

This module covers only the exact piecewise scalar optimization from the proof of
Theorem `bestgain` (binary.tex). The scalar bound is

  `g(h) = (s(1-h) - G_a(h)) / (3+h)`, with `s = 1 - a²`.

The module does not formalize the channel/decoder reduction. That reduction shows the
guessing increase is bounded by this scalar function, with equality structure in
`u = a`, `v = 0`. It is not stated or assumed here.
-/

namespace QGuessComplete

open QGuessFixed QGuessGlobal

/-- The piecewise scalar gain `g(h)` for fixed `a`. It uses the first branch below
`k_a = √((1-a)/(1+a))` and the second branch from `k_a` on. -/
noncomputable def gain (a h : ℝ) : ℝ := if h < kk a then g1 a h else s2 a h

/-- The fixed-`a` maximizer `h* = 3/(√(16+24a) - 1)`. -/
noncomputable def hstar (a : ℝ) : ℝ := 3 / (Real.sqrt (16 + 24 * a) - 1)

lemma s2_eq_g (a h : ℝ) : s2 a h = QGuessGlobal.g a h := by
  unfold QGuessFixed.s2 QGuessGlobal.g
  rfl

lemma Delta_pos (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : 0 < Delta a := by
  obtain ⟨_, _, ht4, _⟩ := sqrt_facts a ha0
  unfold Delta
  apply div_pos
  · exact mul_pos (by linarith) (pow_pos ha0 2)
  · linarith

lemma hstar_pos (a : ℝ) (ha0 : 0 < a) : 0 < hstar a := by
  obtain ⟨_, _, ht4, _⟩ := sqrt_facts a ha0
  unfold hstar
  exact div_pos (by norm_num) (by linarith)

lemma kk_pos (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : 0 < kk a :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Strict version on the first branch. `g1` is strictly increasing on `[0, k_a]`.
By cross multiplication, the slope numerator is `3a² - (1 - a² - √(1-a²)) > 0`.
Since `g1(k_a) = s2(k_a) ≤ Δ(a)`, we get `g1 a h < Δ(a)` for `h < k_a`. -/
lemma first_branch_lt (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (h0 : 0 ≤ h)
    (hk : h < kk a) : g1 a h < Delta a := by
  set q := kk a with hqdef
  have hfrac : 0 < (1 - a) / (1 + a) := div_pos (by linarith) (by linarith)
  have hqpos : 0 < q := Real.sqrt_pos.mpr hfrac
  have hq2 : q ^ 2 = (1 - a) / (1 + a) := Real.sq_sqrt hfrac.le
  have e : (1 - a) / (1 + a) * (1 + a) = 1 - a :=
    div_mul_cancel₀ _ (by linarith : (0:ℝ) < 1 + a).ne'
  have hq3 : q ^ 2 * (1 + a) = 1 - a := by rw [hq2]; exact e
  have hcs : (q * (1 + a)) ^ 2 = 1 - a ^ 2 := by linear_combination (1 + a) * hq3
  have hcnn : 0 ≤ q * (1 + a) := mul_nonneg hqpos.le (by linarith)
  have hc : Real.sqrt (1 - a ^ 2) = q * (1 + a) := by
    rw [← hcs]
    exact Real.sqrt_sq hcnn
  have hc1 : q * (1 + a) ≤ 1 := by
    nlinarith [hcs, mul_pos hqpos (by linarith : (0:ℝ) < 1 + a), sq_nonneg a]
  have hcc : q * (1 + a) * (q * (1 + a)) ≤ q * (1 + a) * 1 :=
    mul_le_mul_of_nonneg_left hc1 hcnn
  have hcge : 1 - a ^ 2 ≤ q * (1 + a) := by nlinarith [hcc, hcs]
  have hB : 0 < 3 * a ^ 2 - (1 - a ^ 2 - q * (1 + a)) := by
    nlinarith [pow_pos ha0 2, hcge]
  have hne1 : (3 + q) ≠ 0 := (by linarith : (0:ℝ) < 3 + q).ne'
  have hne2 : (3 + h) ≠ 0 := (by linarith : (0:ℝ) < 3 + h).ne'
  have hgk : g1 a q = s2 a q := by
    unfold g1 s2
    rw [hc, div_eq_div_iff hne1 (mul_ne_zero (mul_ne_zero (by norm_num) hqpos.ne') hne1)]
    linear_combination (-(3 + q)) * hq3
  have hmono : g1 a h < g1 a q := by
    unfold g1
    rw [hc]
    have key : ((1 - a ^ 2) * (1 - q) - (q * (1 + a) - q)) / (3 + q)
        - ((1 - a ^ 2) * (1 - h) - (q * (1 + a) - h)) / (3 + h)
        = (q - h) * (3 * a ^ 2 - (1 - a ^ 2 - q * (1 + a))) / ((3 + q) * (3 + h)) := by
      rw [div_sub_div _ _ hne1 hne2]
      congr 1
      ring
    have hp : 0 < (q - h) * (3 * a ^ 2 - (1 - a ^ 2 - q * (1 + a))) / ((3 + q) * (3 + h)) :=
      div_pos (mul_pos (by linarith) hB)
        (mul_pos (by linarith : (0:ℝ) < 3 + q) (by linarith : (0:ℝ) < 3 + h))
    linarith [key, hp]
  calc g1 a h < g1 a q := hmono
    _ = s2 a q := hgk
    _ ≤ Delta a := (second_branch_max a q ha0 ha1 hqpos).1

-- Scope: exact fixed-a optimization of the piecewise scalar gain (not the channel reduction).
-- For 0<a<1 and 0≤h≤1 we have 0<Δ(a) and gain a h ≤ Δ(a).
-- Equality holds iff h = 3/(√(16+24a)-1).
-- That maximizer lies in [k_a, 1), so it is on the second branch, and it attains Δ(a).
theorem fixed_a_opt (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 < Delta a ∧ gain a h ≤ Delta a ∧ (gain a h = Delta a ↔ h = hstar a) ∧
      (kk a ≤ hstar a ∧ hstar a < 1 ∧ gain a (hstar a) = Delta a) := by
  have hk1 : kk a ≤ hstar a := (maximizer_in_range a ha0 ha1).1
  have hk2 : hstar a < 1 := (maximizer_in_range a ha0 ha1).2
  have hsm : ∀ x : ℝ, 0 < x → s2 a x ≤ Delta a ∧ (s2 a x = Delta a ↔ x = hstar a) :=
    fun x hx => second_branch_max a x ha0 ha1 hx
  have hgs : gain a (hstar a) = Delta a := by
    unfold gain
    rw [if_neg (not_lt.mpr hk1)]
    exact ((hsm _ (hstar_pos a ha0)).2).mpr rfl
  have hD := Delta_pos a ha0 ha1
  by_cases hb : h < kk a
  · have hlt := first_branch_lt a h ha0 ha1 h0 hb
    have hg : gain a h = g1 a h := by unfold gain; rw [if_pos hb]
    refine ⟨hD, by rw [hg]; exact hlt.le, ?_, hk1, hk2, hgs⟩
    constructor
    · intro heq
      exfalso
      rw [hg] at heq
      linarith
    · intro hh
      exfalso
      rw [hh] at hb
      linarith
  · have hkh : kk a ≤ h := not_lt.mp hb
    have hpos : 0 < h := lt_of_lt_of_le (kk_pos a ha0 ha1) hkh
    have hg : gain a h = s2 a h := by unfold gain; rw [if_neg hb]
    rw [hg]
    exact ⟨hD, (hsm h hpos).1, (hsm h hpos).2, hk1, hk2, hgs⟩

lemma delta_le_z (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Delta a = QGuessGlobal.g a (hstar a) ∧ QGuessGlobal.g a (hstar a) ≤ z := by
  have hp := hstar_pos a ha0
  have h1 : hstar a < 1 := (maximizer_in_range a ha0 ha1).2
  have e : s2 a (hstar a) = Delta a := ((second_branch_max a (hstar a) ha0 ha1 hp).2).mpr rfl
  rw [s2_eq_g] at e
  exact ⟨e.symm, global_sup.1 a (hstar a) ha0.le ha1.le hp h1.le⟩

lemma attain_gain : gain ((3 + k) / 12) (k / 7) = z := by
  obtain ⟨_, _, hk7, _, hbr⟩ := feasible
  have hkk : kk ((3 + k) / 12) ≤ k / 7 := by
    unfold kk
    calc Real.sqrt ((1 - (3 + k) / 12) / (1 + (3 + k) / 12))
        ≤ Real.sqrt ((k / 7) ^ 2) := Real.sqrt_le_sqrt hbr
      _ = k / 7 := Real.sqrt_sq hk7.le
  unfold gain
  rw [if_neg (not_lt.mpr hkk), s2_eq_g]
  exact attain

-- Scope: exact global optimization of the piecewise scalar gain over 0<a<1, 0≤h≤1
-- (not the channel/decoder reduction). The bound is gain ≤ z = (33-7√21)/72.
-- Equality holds iff h = √21/7 and a = (3+√21)/12. This feasible point attains z, and z > 0.
theorem global_opt :
    (∀ a h : ℝ, 0 < a → a < 1 → 0 ≤ h → h ≤ 1 → gain a h ≤ z) ∧
    (∀ a h : ℝ, 0 < a → a < 1 → 0 ≤ h → h ≤ 1 →
      (gain a h = z ↔ h = k / 7 ∧ a = (3 + k) / 12)) ∧
    (0 < (3 + k) / 12 ∧ (3 + k) / 12 < 1 ∧ 0 ≤ k / 7 ∧ k / 7 ≤ 1 ∧
      gain ((3 + k) / 12) (k / 7) = z) ∧ 0 < z := by
  obtain ⟨fa0, fa1, fh0, fh1, _⟩ := feasible
  refine ⟨?_, ?_, ⟨fa0, fa1, fh0.le, fh1.le, attain_gain⟩, z_pos⟩
  · intro a h ha0 ha1 h0 h1
    have hf := (fixed_a_opt a h ha0 ha1 h0 h1).2.1
    obtain ⟨e, hle⟩ := delta_le_z a ha0 ha1
    linarith
  · intro a h ha0 ha1 h0 h1
    constructor
    · intro heq
      have hfx := fixed_a_opt a h ha0 ha1 h0 h1
      have hf := hfx.2.1
      obtain ⟨e, hle⟩ := delta_le_z a ha0 ha1
      have hg : QGuessGlobal.g a (hstar a) = z := by linarith
      have hp := hstar_pos a ha0
      have h1' : hstar a < 1 := (maximizer_in_range a ha0 ha1).2
      obtain ⟨hs7, haeq⟩ :=
        (global_sup.2.1 a (hstar a) ha0.le ha1.le hp h1'.le).mp hg
      have hgd : gain a h = Delta a := by linarith
      have hh : h = hstar a := hfx.2.2.1.mp hgd
      exact ⟨hh.trans hs7, haeq⟩
    · rintro ⟨rfl, rfl⟩
      exact attain_gain

end QGuessComplete

#print axioms QGuessComplete.fixed_a_opt
#print axioms QGuessComplete.global_opt
