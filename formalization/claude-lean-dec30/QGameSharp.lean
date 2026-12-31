import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QGameCore
import QGameMix
import QGameSplit
import QMeanOverlap
import QGameComponent
import QGuessFixed
import QGuessGlobal
import QGuessComplete
import QGameThreeExact

/-!
# QGameSharp

This module assembles the main upper bound of Theorem `bestgain` (binary.tex) on the
actual finite Gram game `QGameCore.play`. Guess sets are arbitrary finite types.

Scope and limits:

* Only the Gram representation is used. Decoder laws are `Law w P Q H`, meaning
  marginals `P` and `Q` with a coupling `H` satisfying `H i ^ 2 ≤ P i * Q i`.
* The reduction from "binary dominance with memory" (Theorem `fourorders`) is not
  formalised. It enters only as the explicit scalar hypothesis
  `u ≤ sqrt(1 - s + s v²)`.
* The quantum realisability of flagged mixtures is not formalised. It is replaced by
  the exact Gram-level mixing lemma `QGameMix.play_mix`.
-/

namespace QGameSharp

open QGameCore QGuessFixed QGuessComplete QGameTriplesUpper

-- Scope: main upper bound on the Gram game. Hypotheses: f, g ≥ 0 with total mass 1,
-- k a maximal prior, 0 < a < 1, s = 1 - a², 0 ≤ u ≤ 1, 0 ≤ v ≤ 1, and the scalar
-- dominance hypothesis u ≤ sqrt(1 - s + s v²). Then every target law at overlap v
-- is matched by a source law at overlap u, losing at most Δ(a) after rescaling.
theorem main_upper {I : Type} [Fintype I] (f g : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hsum : ∑ i, (f i + g i) = 1)
    (k : I) (hmax : ∀ i, f i + g i ≤ f k + g k)
    {a s u v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs : s = 1 - a ^ 2)
    (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) (hv0 : 0 ≤ v) (_hv1 : v ≤ 1)
    (hu : u ≤ Real.sqrt (1 - s + s * v ^ 2))
    {P Q H : I → ℝ} (hL : Law v P Q H) :
    play u f g (s * score f g P Q + (1 - s) * (f k + g k) - Delta a) := by
  classical
  obtain ⟨m, X, Y, B, w, hm0, hm1, hlaw, hsupp, hw, hmean, hscore⟩ :=
    QGameSplit.gram_split hL
  have hs0 : 0 ≤ s := by rw [hs]; nlinarith
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith [sq_nonneg a]
  have hmatch : u ≤ ∑ j, m j * QMeanOverlap.xs s (w j) :=
    QMeanOverlap.component_matching Finset.univ m w hs0 hs1 (fun j _ => hm0 j) hm1
      (fun j _ => (hw j).1) (fun j _ => (hw j).2) hv0 hmean hu
  have hplay : play u f g
      (∑ j, m j * (s * score f g (X j) (Y j) + (1 - s) * (f k + g k) - Delta a)) :=
    QGameMix.play_mix u f g (fun j => QMeanOverlap.xs s (w j))
      (fun j => s * score f g (X j) (Y j) + (1 - s) * (f k + g k) - Delta a) m hm0 hm1
      (by rw [abs_of_nonneg hu0]; exact hmatch)
      (fun j hj => QGameComponent.component_upper f g hf hg hsum k hmax j.1 j.2
        (hlaw j hj) (hsupp j) (hw j).1 (hw j).2 ha0 ha1 hs)
  refine play_mono hplay (le_refl _) ?_
  have e : ∑ j, m j * (s * score f g (X j) (Y j) + (1 - s) * (f k + g k) - Delta a)
      = s * ∑ j, m j * score f g (X j) (Y j)
        + ((1 - s) * (f k + g k) - Delta a) * ∑ j, m j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e, hm1, hscore f g]
  linarith

-- Scope: the erasure-flag corollary. Take r₁ > 0 and r₂ = r₁ * s. On erasure both
-- devices guess the largest prior q. The target score (survival r₂, overlap v) exceeds
-- the source score of some actual source law (survival r₁, overlap u) by at most
-- r₁ Δ(a), and r₁ Δ(a) ≤ r₁ z with z = (33 - 7√21)/72.
theorem erasure_gap {I : Type} [Fintype I] (f g : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hsum : ∑ i, (f i + g i) = 1)
    (k : I) (hmax : ∀ i, f i + g i ≤ f k + g k)
    {a s u v r₁ r₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs : s = 1 - a ^ 2)
    (hr1 : 0 < r₁) (hr2 : r₂ = r₁ * s)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hu : u ≤ Real.sqrt (1 - s + s * v ^ 2))
    {P Q H : I → ℝ} (hL : Law v P Q H) :
    ∃ P' Q' H' : I → ℝ, Law u P' Q' H' ∧
      (r₂ * score f g P Q + (1 - r₂) * (f k + g k))
        - (r₁ * score f g P' Q' + (1 - r₁) * (f k + g k)) ≤ r₁ * Delta a ∧
      r₁ * Delta a ≤ r₁ * QGuessGlobal.z := by
  obtain ⟨P', Q', H', hL', ht⟩ :=
    main_upper f g hf hg hsum k hmax ha0 ha1 hs hu0 hu1 hv0 hv1 hu hL
  have hm := mul_le_mul_of_nonneg_left ht hr1.le
  refine ⟨P', Q', H', hL', ?_, ?_⟩
  · rw [hr2]
    nlinarith [hm]
  · exact mul_le_mul_of_nonneg_left
      (QGameThreeExact.global_corollary.1 a ha0 ha1) hr1.le

-- Scope: sharpness, using the verified attainment QGameThreeExact.three_message_exact.
-- Use three messages with h = hstar a and weights fw, gw. Some target law at overlap 0
-- has the following property. Every source law at overlap a scores at most
-- (1-a²)·score + a²·q - Δ(a). By main_upper with u = a and v = 0, this value is also
-- attained, so the bound Δ(a) of main_upper cannot be improved.
theorem sharp_attained (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ P Q H : Fin 3 → ℝ, Law 0 P Q H ∧
      (∀ P' Q' H' : Fin 3 → ℝ, Law a P' Q' H' →
        score (fw (hstar a)) (gw (hstar a)) P' Q' ≤
          (1 - a ^ 2) * score (fw (hstar a)) (gw (hstar a)) P Q
            + (1 - (1 - a ^ 2)) * (fw (hstar a) 2 + gw (hstar a) 2) - Delta a) ∧
      play a (fw (hstar a)) (gw (hstar a))
        ((1 - a ^ 2) * score (fw (hstar a)) (gw (hstar a)) P Q
          + (1 - (1 - a ^ 2)) * (fw (hstar a) 2 + gw (hstar a) 2) - Delta a) := by
  obtain ⟨⟨_, _⟩, ⟨hw, hws, hwm, hq⟩, hopt, htarget, -⟩ :=
    QGameThreeExact.three_message_exact a (hstar a) ha0 ha1 rfl
  obtain ⟨P, Q, H, hL, hsc, -⟩ := hopt 0 (Or.inl rfl)
  obtain ⟨_, _, _, _, _, hup⟩ := hopt a (Or.inr rfl)
  refine ⟨P, Q, H, hL, fun P' Q' H' hL' => ?_, ?_⟩
  · have := hup P' Q' H' hL'
    rw [hsc, hq]
    linarith [htarget]
  · have e : 1 - (1 - a ^ 2) + (1 - a ^ 2) * (0:ℝ) ^ 2 = a ^ 2 := by ring
    have hu : a ≤ Real.sqrt (1 - (1 - a ^ 2) + (1 - a ^ 2) * (0:ℝ) ^ 2) := by
      rw [e, Real.sqrt_sq ha0.le]
    exact main_upper (fw (hstar a)) (gw (hstar a)) (fun i => (hw i).1) (fun i => (hw i).2)
      hws 2 hwm ha0 ha1 rfl ha0.le ha1.le (le_refl 0) (by norm_num) hu hL

end QGameSharp

#print axioms QGameSharp.main_upper
#print axioms QGameSharp.erasure_gap
#print axioms QGameSharp.sharp_attained
