import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import QGameCore
import QDecoderOpt
import QGameTriplesLower
import QGameTriplesUpper
import QGuessComplete

namespace QGameThreeExact

open QGuessFixed QGuessComplete QGameTriplesUpper

/-- The largest joint prior `q = (1+h)/(3+h)`. -/
noncomputable def qv (h : ℝ) : ℝ := (1 + h) / (3 + h)

/-- The optimal score at overlap `c`: `t = q + G c h/(3+h)`. -/
noncomputable def tv (c h : ℝ) : ℝ := qv h + QDecoderOpt.G c h / (3 + h)

lemma weights_facts (h : ℝ) (h0 : 0 ≤ h) :
    (∀ i, 0 ≤ fw h i ∧ 0 ≤ gw h i) ∧ (∑ i, (fw h i + gw h i) = 1) ∧
    (∀ i, fw h i + gw h i ≤ fw h 2 + gw h 2) ∧ fw h 2 + gw h 2 = qv h := by
  have h3 : 0 < 3 + h := by linarith
  have A : 0 ≤ 1 / (3 + h) := div_nonneg (by norm_num) h3.le
  have B : 0 ≤ (1 + h) / 2 / (3 + h) :=
    div_nonneg (div_nonneg (by linarith) (by norm_num)) h3.le
  have C : 1 / (3 + h) ≤ (1 + h) / 2 / (3 + h) + (1 + h) / 2 / (3 + h) := by
    have e : (1 + h) / 2 / (3 + h) + (1 + h) / 2 / (3 + h) - 1 / (3 + h)
        = h / (3 + h) := by ring
    have : 0 ≤ h / (3 + h) := div_nonneg h0 h3.le
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · show 0 ≤ fw h 0 ∧ 0 ≤ gw h 0
      rw [fw0, gw0]; exact ⟨A, le_refl 0⟩
    · show 0 ≤ fw h 1 ∧ 0 ≤ gw h 1
      rw [fw1, gw1]; exact ⟨le_refl 0, A⟩
    · show 0 ≤ fw h 2 ∧ 0 ≤ gw h 2
      rw [fw2, gw2]; exact ⟨B, B⟩
  · rw [Fin.sum_univ_three, fw0, fw1, fw2, gw0, gw1, gw2]
    calc 1 / (3 + h) + 0 + (0 + 1 / (3 + h))
          + ((1 + h) / 2 / (3 + h) + (1 + h) / 2 / (3 + h)) = (3 + h) / (3 + h) := by ring
      _ = 1 := div_self h3.ne'
  · intro i
    fin_cases i
    · show fw h 0 + gw h 0 ≤ fw h 2 + gw h 2
      rw [fw0, gw0, fw2, gw2]; linarith
    · show fw h 1 + gw h 1 ≤ fw h 2 + gw h 2
      rw [fw1, gw1, fw2, gw2]; linarith
    · show fw h 2 + gw h 2 ≤ fw h 2 + gw h 2
      exact le_refl _
  · rw [fw2, gw2]; unfold qv; ring

/-- Scope: for any `0 ≤ c < 1`, `0 ≤ h ≤ 1`, some Gram law at overlap `c` attains
score `t = q + G c h/(3+h)`, and every Gram law at overlap `c` scores at most `t`. -/
theorem game_opt (c h : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∃ P Q H : Fin 3 → ℝ, QGameCore.Law c P Q H ∧
      QGameCore.score (fw h) (gw h) P Q = tv c h ∧
      ∀ P' Q' H' : Fin 3 → ℝ, QGameCore.Law c P' Q' H' →
        QGameCore.score (fw h) (gw h) P' Q' ≤ tv c h := by
  have htv : tv c h = (1 + h + QDecoderOpt.G c h) / (3 + h) := by unfold tv qv; ring
  obtain ⟨P, Q, H, hL, hv⟩ := QGameTriplesLower.triples_attain c h hc0 hc1 h0 h1
  refine ⟨P, Q, H, hL, ?_, ?_⟩
  · have E : QGameCore.score (fw h) (gw h) P Q
        = (P 0 + Q 1 + (1 + h) / 2 * (P 2 + Q 2)) / (3 + h) := by
      unfold QGameCore.score
      rw [Fin.sum_univ_three, fw0, fw1, fw2, gw0, gw1, gw2]
      ring
    rw [E, htv, ← hv]
    ring
  · intro P' Q' H' hL'
    rw [htv]
    exact QGameTriplesUpper.triples_score_upper c h P' Q' H' hL' hc0 hc1 h0 h1

lemma g1_kk (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : g1 a (kk a) = s2 a (kk a) := by
  have hfrac : 0 < (1 - a) / (1 + a) := div_pos (by linarith) (by linarith)
  have hqpos : 0 < kk a := Real.sqrt_pos.mpr hfrac
  have hq2 : kk a ^ 2 = (1 - a) / (1 + a) := Real.sq_sqrt hfrac.le
  have e : (1 - a) / (1 + a) * (1 + a) = 1 - a :=
    div_mul_cancel₀ _ (by linarith : (0:ℝ) < 1 + a).ne'
  have hq3 : kk a ^ 2 * (1 + a) = 1 - a := by rw [hq2]; exact e
  have hcs : (kk a * (1 + a)) ^ 2 = 1 - a ^ 2 := by linear_combination (1 + a) * hq3
  have hcnn : 0 ≤ kk a * (1 + a) := mul_nonneg hqpos.le (by linarith)
  have hc : Real.sqrt (1 - a ^ 2) = kk a * (1 + a) := by
    rw [← hcs]; exact Real.sqrt_sq hcnn
  have hne1 : (3 + kk a) ≠ 0 := (by linarith : (0:ℝ) < 3 + kk a).ne'
  unfold g1 s2
  rw [hc, div_eq_div_iff hne1 (mul_ne_zero (mul_ne_zero (by norm_num) hqpos.ne') hne1)]
  linear_combination (-(3 + kk a)) * hq3

/-- The decoder expression equals the piecewise gain, using the branch of `G`. -/
lemma E_eq_gain (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (h0 : 0 ≤ h) :
    ((1 - a ^ 2) * (1 - h) - QDecoderOpt.G a h) / (3 + h) = gain a h := by
  by_cases hlt : h < kk a
  · have hk' : h ≤ Real.sqrt ((1 - a) / (1 + a)) := hlt.le
    unfold QDecoderOpt.G gain
    rw [if_pos hk', if_pos hlt, g1]
  · by_cases heq : h = kk a
    · have hk' : h ≤ Real.sqrt ((1 - a) / (1 + a)) := le_of_eq heq
      unfold QDecoderOpt.G gain
      rw [if_pos hk', if_neg hlt]
      have := g1_kk a ha0 ha1
      rw [← heq] at this
      rw [← this, g1]
    · have hgt : kk a < h := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hk' : ¬ (h ≤ Real.sqrt ((1 - a) / (1 + a))) := not_le.mpr hgt
      have hpos : 0 < h := lt_trans (kk_pos a ha0 ha1) hgt
      have h3 : (0:ℝ) < 3 + h := by linarith
      unfold QDecoderOpt.G gain
      rw [if_neg hk', if_neg hlt]
      unfold s2
      have hinv : h⁻¹ * h = 1 := inv_mul_cancel₀ hpos.ne'
      have hne2 : (2 * h * (3 + h)) ≠ 0 :=
        (mul_pos (mul_pos (by norm_num) hpos) h3).ne'
      rw [div_eq_div_iff h3.ne' hne2]
      linear_combination (-(1 - a) * (3 + h)) * hinv

lemma target_eq (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (1 - a ^ 2) * tv 0 h + a ^ 2 * qv h - tv a h = gain a h := by
  rw [← E_eq_gain a h ha0 ha1 h0]
  unfold tv qv
  rw [QGameTriplesLower.G_zero h h1]
  ring

/-- Scope (main theorem): for `0<a<1`, `h = hstar a`, with weights
`f=(1,0,(1+h)/2)/(3+h)`, `g=(0,1,(1+h)/2)/(3+h)`: `f,g ≥ 0`, `∑(f+g)=1`,
`q = f 2 + g 2` is the maximal joint prior; for `c = 0` and `c = a` the optimum
`t = q + G c h/(3+h)` over all Gram laws is attained; the target
`(1-a²) t₀ + a² q - t_a` equals `Δ(a)`, and for every `h' ∈ [0,1]` the same target
is `≤ Δ(a)` with equality iff `h' = hstar a`. -/
theorem three_message_exact (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hh : h = hstar a) :
    (0 < h ∧ h < 1) ∧
    ((∀ i, 0 ≤ fw h i ∧ 0 ≤ gw h i) ∧ (∑ i, (fw h i + gw h i) = 1) ∧
      (∀ i, fw h i + gw h i ≤ fw h 2 + gw h 2) ∧ fw h 2 + gw h 2 = qv h) ∧
    (∀ c : ℝ, (c = 0 ∨ c = a) → ∃ P Q H : Fin 3 → ℝ, QGameCore.Law c P Q H ∧
      QGameCore.score (fw h) (gw h) P Q = tv c h ∧
      ∀ P' Q' H' : Fin 3 → ℝ, QGameCore.Law c P' Q' H' →
        QGameCore.score (fw h) (gw h) P' Q' ≤ tv c h) ∧
    (1 - a ^ 2) * tv 0 h + a ^ 2 * qv h - tv a h = Delta a ∧
    (∀ h' : ℝ, 0 ≤ h' → h' ≤ 1 →
      ((1 - a ^ 2) * tv 0 h' + a ^ 2 * qv h' - tv a h' ≤ Delta a ∧
       ((1 - a ^ 2) * tv 0 h' + a ^ 2 * qv h' - tv a h' = Delta a ↔ h' = hstar a))) := by
  subst hh
  have hp := hstar_pos a ha0
  have hlt : hstar a < 1 := (maximizer_in_range a ha0 ha1).2
  refine ⟨⟨hp, hlt⟩, weights_facts _ hp.le, ?_, ?_, ?_⟩
  · intro c hc
    rcases hc with hc | hc
    · rw [hc]; exact game_opt 0 _ (le_refl _) (by norm_num) hp.le hlt.le
    · rw [hc]; exact game_opt a _ ha0.le ha1 hp.le hlt.le
  · rw [target_eq a _ ha0 ha1 hp.le hlt.le]
    exact (fixed_a_opt a _ ha0 ha1 hp.le hlt.le).2.2.2.2.2
  · intro h' h0 h1
    rw [target_eq a h' ha0 ha1 h0 h1]
    have hf := fixed_a_opt a h' ha0 ha1 h0 h1
    exact ⟨hf.2.1, hf.2.2.1⟩

/-- Scope (corollary): `Δ(a) ≤ z = (33-7√21)/72` on `0<a<1`, with equality iff
`a = (3+√21)/12`; there `hstar a = √21/7` and `Δ(a) = z`. -/
theorem global_corollary :
    (∀ a : ℝ, 0 < a → a < 1 → Delta a ≤ QGuessGlobal.z) ∧
    (∀ a : ℝ, 0 < a → a < 1 → (Delta a = QGuessGlobal.z ↔ a = (3 + QGuessGlobal.k) / 12)) ∧
    hstar ((3 + QGuessGlobal.k) / 12) = QGuessGlobal.k / 7 ∧
    Delta ((3 + QGuessGlobal.k) / 12) = QGuessGlobal.z := by
  have hD : ∀ a : ℝ, 0 < a → a < 1 → gain a (hstar a) = Delta a := fun a ha0 ha1 =>
    (fixed_a_opt a (hstar a) ha0 ha1 (hstar_pos a ha0).le
      (maximizer_in_range a ha0 ha1).2.le).2.2.2.2.2
  have hle : ∀ a : ℝ, 0 < a → a < 1 → Delta a ≤ QGuessGlobal.z := by
    intro a ha0 ha1
    rw [← hD a ha0 ha1]
    exact global_opt.1 a (hstar a) ha0 ha1 (hstar_pos a ha0).le
      (maximizer_in_range a ha0 ha1).2.le
  obtain ⟨fa0, fa1, fh0, fh1, hatt⟩ := global_opt.2.2.1
  have hfx := fixed_a_opt _ _ fa0 fa1 fh0 fh1
  have hDz : Delta ((3 + QGuessGlobal.k) / 12) = QGuessGlobal.z := by
    have := hle _ fa0 fa1
    have := hfx.2.1
    linarith
  have hgd : gain ((3 + QGuessGlobal.k) / 12) (QGuessGlobal.k / 7)
      = Delta ((3 + QGuessGlobal.k) / 12) := by rw [hatt, hDz]
  have hhs := hfx.2.2.1.mp hgd
  refine ⟨hle, ?_, hhs.symm, hDz⟩
  intro a ha0 ha1
  constructor
  · intro he
    have hg : gain a (hstar a) = QGuessGlobal.z := by rw [hD a ha0 ha1, he]
    exact ((global_opt.2.1 a (hstar a) ha0 ha1 (hstar_pos a ha0).le
      (maximizer_in_range a ha0 ha1).2.le).mp hg).2
  · intro he
    rw [he]
    exact hDz

end QGameThreeExact

#print axioms QGameThreeExact.game_opt
#print axioms QGameThreeExact.three_message_exact
#print axioms QGameThreeExact.global_corollary
