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

namespace QGameTriplesLower

open QGameCore

/-- Scope: for `0 ≤ c < 1`, `0 ≤ h ≤ 1`, the canonical guessing law on `Fin 3`
built from the decoder optimizer `(U,V)` of `QDecoderOpt.decoder_opt` attains the
decoder value `G c h`.  With `a=(1+c)U/2`, `b=(1-c)V/2`, `x=(a+b)/2+√(ab)`,
`y=(a+b)/2-√(ab)`: `P=(x,y,1-x-y)`, `Q=(y,x,1-x-y)`, `H=((a-b)/2,(a-b)/2,c-a+b)`.
(Here `1-x-y` is written in the equal form `1-a-b`.) -/
theorem triples_attain (c h : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∃ P Q H : Fin 3 → ℝ, Law c P Q H ∧
      P 0 + Q 1 + (1 + h) / 2 * (P 2 + Q 2) - (1 + h) = QDecoderOpt.G c h := by
  obtain ⟨U, V, hU0, hU1, hV0, hV1, hF⟩ := (QDecoderOpt.decoder_opt c h hc0 hc1 h0 h1).2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + c) * U / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1 - c) * V / 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]; exact div_nonneg (mul_nonneg (by linarith) hU0) (by norm_num)
  have hb0 : 0 ≤ b := by
    rw [hb]; exact div_nonneg (mul_nonneg (by linarith) hV0) (by norm_num)
  have ha1 : a ≤ (1 + c) / 2 := by
    rw [ha]; nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 + c by linarith) (sub_nonneg.mpr hU1)]
  have hb1 : b ≤ (1 - c) / 2 := by
    rw [hb]; nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - c by linarith) (sub_nonneg.mpr hV1)]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (a * b) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = a * b := by rw [hs]; exact Real.sq_sqrt (mul_nonneg ha0 hb0)
  have hsle : s ≤ (a + b) / 2 := by
    by_contra hcon
    push_neg at hcon
    have hm : 0 ≤ (a + b) / 2 := by linarith
    nlinarith [mul_lt_mul' hcon.le hcon hm (lt_of_le_of_lt hm hcon), sq_nonneg (a - b)]
  refine ⟨![(a + b) / 2 + s, (a + b) / 2 - s, 1 - a - b],
    ![(a + b) / 2 - s, (a + b) / 2 + s, 1 - a - b],
    ![(a - b) / 2, (a - b) / 2, c - a + b], ?_, ?_⟩
  · unfold Law
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · show 0 ≤ (a + b) / 2 + s ∧ 0 ≤ (a + b) / 2 - s ∧
          ((a - b) / 2) ^ 2 ≤ ((a + b) / 2 + s) * ((a + b) / 2 - s)
        refine ⟨by linarith, by linarith, by nlinarith⟩
      · show 0 ≤ (a + b) / 2 - s ∧ 0 ≤ (a + b) / 2 + s ∧
          ((a - b) / 2) ^ 2 ≤ ((a + b) / 2 - s) * ((a + b) / 2 + s)
        refine ⟨by linarith, by linarith, by nlinarith⟩
      · show 0 ≤ 1 - a - b ∧ 0 ≤ 1 - a - b ∧ (c - a + b) ^ 2 ≤ (1 - a - b) * (1 - a - b)
        refine ⟨by linarith, by linarith, ?_⟩
        nlinarith [mul_nonneg (show 0 ≤ 1 - c - 2 * b by linarith)
          (show 0 ≤ 1 + c - 2 * a by linarith)]
    · rw [Fin.sum_univ_three]
      show (a + b) / 2 + s + ((a + b) / 2 - s) + (1 - a - b) = 1
      ring
    · rw [Fin.sum_univ_three]
      show (a + b) / 2 - s + ((a + b) / 2 + s) + (1 - a - b) = 1
      ring
    · rw [Fin.sum_univ_three]
      show (a - b) / 2 + (a - b) / 2 + (c - a + b) = c
      ring
  · show (a + b) / 2 + s + ((a + b) / 2 + s) + (1 + h) / 2 * ((1 - a - b) + (1 - a - b))
        - (1 + h) = QDecoderOpt.G c h
    rw [← hF]
    unfold QDecoderOpt.F
    have e : Real.sqrt ((1 + c) / 2 * ((1 - c) / 2) * U * V) = s := by
      rw [hs, ha, hb]
      congr 1
      ring
    rw [e, ha, hb]
    ring

/-- The decoder value at `c = 0` is `1 - h` for `h ≤ 1`. -/
theorem G_zero (h : ℝ) (h1 : h ≤ 1) : QDecoderOpt.G 0 h = 1 - h := by
  unfold QDecoderOpt.G
  have e : Real.sqrt ((1 - (0:ℝ)) / (1 + 0)) = 1 := by norm_num
  have e2 : Real.sqrt (1 - (0:ℝ) ^ 2) = 1 := by norm_num
  rw [e, if_pos h1, e2]

/-- Scope: the `c = 0` case — the canonical law attains the perfect survival
optimum `1 - h` for `0 ≤ h ≤ 1`. -/
theorem triples_attain_zero (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∃ P Q H : Fin 3 → ℝ, Law 0 P Q H ∧
      P 0 + Q 1 + (1 + h) / 2 * (P 2 + Q 2) - (1 + h) = 1 - h := by
  obtain ⟨P, Q, H, hL, hv⟩ := triples_attain 0 h (le_refl _) (by norm_num) h0 h1
  exact ⟨P, Q, H, hL, by rw [hv, G_zero h h1]⟩

end QGameTriplesLower

#print axioms QGameTriplesLower.triples_attain
#print axioms QGameTriplesLower.triples_attain_zero
