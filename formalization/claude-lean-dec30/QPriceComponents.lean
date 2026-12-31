import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QGuessFixed
import QGuessGlobal
import QGuessComplete

/-!
# QPriceComponents

This file covers only the scalar part of "the price of the third message" and the
global bound. The channel/decoder reduction is not formalized. That reduction shows
each component's payoff difference is bounded by `D * (s(1-h) - G_a(h))`. Here it
enters only as the hypothesis `CompBound`.
-/

namespace QPriceComponents

open QGuessFixed QGuessGlobal QGuessComplete

/-- `G_a(h)` from the manuscript. The first branch applies for `h < k_a`, the second otherwise. -/
noncomputable def Ga (a h : ℝ) : ℝ :=
  if h < kk a then Real.sqrt (1 - a ^ 2) - h else (1 - a) * (1 / h - h) / 2

/-- The component hypothesis: `0<D≤p`, `2p+q≤1`, `p≤q<p+D`, and
`t ≤ D((1-a²)(1-h) - G_a(h))` with `h=(q-p)/D`. -/
def CompBound (a t q p D : ℝ) : Prop :=
  0 < D ∧ D ≤ p ∧ 2 * p + q ≤ 1 ∧ p ≤ q ∧ q < p + D ∧
    t ≤ D * ((1 - a ^ 2) * (1 - (q - p) / D) - Ga a ((q - p) / D))

/-- Identity `s(1-h) - G_a(h) = (3+h) * gain a h`. -/
lemma G_identity (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (h0 : 0 ≤ h) :
    (1 - a ^ 2) * (1 - h) - Ga a h = (3 + h) * QGuessComplete.gain a h := by
  by_cases hb : h < kk a
  · have e1 : Ga a h = Real.sqrt (1 - a ^ 2) - h := by unfold Ga; rw [if_pos hb]
    have e2 : QGuessComplete.gain a h = g1 a h := by
      unfold QGuessComplete.gain; rw [if_pos hb]
    have hne : (3 + h) ≠ 0 := (by linarith : (0:ℝ) < 3 + h).ne'
    rw [e1, e2]
    unfold QGuessFixed.g1
    rw [mul_comm (3 + h), div_mul_cancel₀ _ hne]
  · have e1 : Ga a h = (1 - a) * (1 / h - h) / 2 := by unfold Ga; rw [if_neg hb]
    have e2 : QGuessComplete.gain a h = s2 a h := by
      unfold QGuessComplete.gain; rw [if_neg hb]
    have hpos : 0 < h := lt_of_lt_of_le (kk_pos a ha0 ha1) (not_lt.mp hb)
    have hne : h ≠ 0 := hpos.ne'
    have hc : 2 * h * (3 + h) ≠ 0 :=
      (mul_pos (mul_pos (by norm_num) hpos) (by linarith : (0:ℝ) < 3 + h)).ne'
    have hinv : h * (1 / h) = 1 := mul_one_div_cancel hne
    rw [e1, e2]
    unfold QGuessFixed.s2
    apply mul_right_cancel₀ hc
    rw [mul_assoc (3 + h), div_mul_cancel₀ _ hc]
    linear_combination (-(1 - a) * (3 + h)) * hinv

-- Scope: a single component. The bound D(s(1-h)-G_a(h)) is ≤ Δ(a), hence t ≤ Δ(a).
-- If t = Δ(a), then D = p, 2p+q = 1 and h = 3/(√(16+24a)-1).
theorem component_bound (a t q p D : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hc : CompBound a t q p D) :
    D * ((1 - a ^ 2) * (1 - (q - p) / D) - Ga a ((q - p) / D)) ≤ QGuessFixed.Delta a ∧
      t ≤ QGuessFixed.Delta a ∧
      (t = QGuessFixed.Delta a → D = p ∧ 2 * p + q = 1 ∧ (q - p) / D = hstar a) := by
  obtain ⟨hD, hDp, hn, hpq, hqD, ht⟩ := hc
  set h := (q - p) / D with hdef
  have hhD : h * D = q - p := by rw [hdef]; exact div_mul_cancel₀ _ hD.ne'
  have h0 : 0 ≤ h := by rw [hdef]; exact div_nonneg (by linarith) hD.le
  have h1 : h < 1 := by rw [hdef]; exact (div_lt_one hD).mpr (by linarith)
  have hid := G_identity a h ha0 ha1 h0
  obtain ⟨hDel, hgle, hgeq, -⟩ := fixed_a_opt a h ha0 ha1 h0 h1.le
  have hXpos : 0 < D * (3 + h) := mul_pos hD (by linarith)
  have hXe : D * (3 + h) = 3 * D + (q - p) := by linear_combination hhD
  have hX1 : D * (3 + h) ≤ 1 := by linarith
  have hb : D * ((1 - a ^ 2) * (1 - h) - Ga a h) = D * (3 + h) * QGuessComplete.gain a h := by
    rw [hid]; ring
  have hb2 : D * (3 + h) * QGuessComplete.gain a h ≤ D * (3 + h) * QGuessFixed.Delta a :=
    mul_le_mul_of_nonneg_left hgle hXpos.le
  have hb3 : D * (3 + h) * QGuessFixed.Delta a ≤ QGuessFixed.Delta a := by
    have := mul_le_mul_of_nonneg_right hX1 hDel.le
    linarith
  refine ⟨by rw [hb]; linarith, by linarith, ?_⟩
  intro heq
  have hY : QGuessComplete.gain a h = QGuessFixed.Delta a := by
    by_contra hne
    have hlt : QGuessComplete.gain a h < QGuessFixed.Delta a := lt_of_le_of_ne hgle hne
    have := mul_lt_mul_of_pos_left hlt hXpos
    linarith
  have hb' : D * ((1 - a ^ 2) * (1 - h) - Ga a h) = D * (3 + h) * QGuessFixed.Delta a := by
    rw [hb, hY]
  have hXeq : D * (3 + h) = 1 := by
    by_contra hne
    have hlt : D * (3 + h) < 1 := lt_of_le_of_ne hX1 hne
    have := mul_lt_mul_of_pos_right hlt hDel
    linarith
  refine ⟨by linarith, by linarith, hgeq.mp hY⟩

-- Scope: a component that misses its bound has t < Δ(a). Missing means one of:
-- a strict component bound, D < p, 2p+q < 1, or h ≠ h*.
theorem component_strict (a t q p D : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hc : CompBound a t q p D)
    (hmiss : t < D * ((1 - a ^ 2) * (1 - (q - p) / D) - Ga a ((q - p) / D)) ∨
      D < p ∨ 2 * p + q < 1 ∨ (q - p) / D ≠ hstar a) :
    t < QGuessFixed.Delta a := by
  obtain ⟨hb, hle, heq⟩ := component_bound a t q p D ha0 ha1 hc
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    obtain ⟨e1, e2, e3⟩ := heq h
    rcases hmiss with m | m | m | m
    · linarith
    · linarith
    · linarith
    · exact m e3

-- Scope: the global scalar bound over a finite mixture of components. This is not the
-- channel reduction, which enters only as the per-component hypothesis.
-- (1) ∑ w t ≤ Δ(a) ≤ z.
-- (2) The inequality is strict if an active component has t < Δ(a) or misses its bound.
-- (3) Equality forces t = Δ(a), D = p, 2p+q = 1 and h = h* on every active component.
theorem global_bound {ι : Type*} (s : Finset ι) (a : ℝ) (w t : ι → ℝ)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hcomp : ∀ i ∈ s, t i ≤ 0 ∨ ∃ q p D, CompBound a (t i) q p D) :
    (∑ i ∈ s, w i * t i ≤ QGuessFixed.Delta a ∧ QGuessFixed.Delta a ≤ QGuessGlobal.z) ∧
    ((∃ i ∈ s, 0 < w i ∧ t i < QGuessFixed.Delta a) →
      ∑ i ∈ s, w i * t i < QGuessFixed.Delta a) ∧
    ((∃ i ∈ s, 0 < w i ∧ ∃ q p D, CompBound a (t i) q p D ∧
        (t i < D * ((1 - a ^ 2) * (1 - (q - p) / D) - Ga a ((q - p) / D)) ∨
          D < p ∨ 2 * p + q < 1 ∨ (q - p) / D ≠ hstar a)) →
      ∑ i ∈ s, w i * t i < QGuessFixed.Delta a) ∧
    (∑ i ∈ s, w i * t i = QGuessFixed.Delta a → ∀ i ∈ s, 0 < w i →
      t i = QGuessFixed.Delta a ∧ (∃ q p D, CompBound a (t i) q p D) ∧
      ∀ q p D, CompBound a (t i) q p D → D = p ∧ 2 * p + q = 1 ∧ (q - p) / D = hstar a) := by
  have hDel := QGuessComplete.Delta_pos a ha0 ha1
  have hle_each : ∀ i ∈ s, t i ≤ QGuessFixed.Delta a := by
    intro i hi
    rcases hcomp i hi with h | ⟨q, p, D, hc⟩
    · linarith
    · exact (component_bound a (t i) q p D ha0 ha1 hc).2.1
  have hsumD : ∑ i ∈ s, w i * QGuessFixed.Delta a = QGuessFixed.Delta a := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hstrict : (∃ i ∈ s, 0 < w i ∧ t i < QGuessFixed.Delta a) →
      ∑ i ∈ s, w i * t i < QGuessFixed.Delta a := by
    rintro ⟨i, hi, hwi, hlt⟩
    have := Finset.sum_lt_sum
      (fun j hj => mul_le_mul_of_nonneg_left (hle_each j hj) (hw j hj))
      ⟨i, hi, mul_lt_mul_of_pos_left hlt hwi⟩
    linarith
  refine ⟨⟨?_, ?_⟩, hstrict, ?_, ?_⟩
  · calc ∑ i ∈ s, w i * t i ≤ ∑ i ∈ s, w i * QGuessFixed.Delta a :=
          Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hle_each i hi) (hw i hi))
      _ = QGuessFixed.Delta a := hsumD
  · obtain ⟨e, hle⟩ := delta_le_z a ha0 ha1
    rw [e]; exact hle
  · rintro ⟨i, hi, hwi, q, p, D, hc, hmiss⟩
    exact hstrict ⟨i, hi, hwi, component_strict a (t i) q p D ha0 ha1 hc hmiss⟩
  · intro heq i hi hwi
    have ht : t i = QGuessFixed.Delta a := by
      by_contra hne
      have := hstrict ⟨i, hi, hwi, lt_of_le_of_ne (hle_each i hi) hne⟩
      linarith
    refine ⟨ht, ?_, ?_⟩
    · rcases hcomp i hi with h | hex
      · exfalso; linarith
      · exact hex
    · intro q p D hc
      exact (component_bound a (t i) q p D ha0 ha1 hc).2.2 ht

end QPriceComponents

#print axioms QPriceComponents.component_bound
#print axioms QPriceComponents.component_strict
#print axioms QPriceComponents.global_bound
