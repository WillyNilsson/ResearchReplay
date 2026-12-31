import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GowersGap

/-- The upper comparison function `U(s) = √(s+1) - √s`. -/
noncomputable def U (s : ℝ) : ℝ := Real.sqrt (s + 1) - Real.sqrt s

/-- The lower comparison function `V_H^*(s) = H (√s - √((s - 1/H)_+))`. -/
noncomputable def V (H s : ℝ) : ℝ := H * (Real.sqrt s - Real.sqrt (max (s - 1 / H) 0))

/-- The explicit uniform constant `κ_B = 1 / (8 (√(B+1))^3)`. -/
noncomputable def kappa (B : ℝ) : ℝ := 1 / (8 * (Real.sqrt (B + 1)) ^ 3)

/-- Pointwise explicit gap for `0 < 1/H ≤ s`. -/
theorem gap_explicit {H s : ℝ} (hH : 0 < H) (hs : 1 / H ≤ s) :
    1 / (2 * Real.sqrt s * (Real.sqrt (s + 1) + Real.sqrt s) ^ 2)
        ≤ H * (Real.sqrt s - Real.sqrt (s - 1 / H)) - (Real.sqrt (s + 1) - Real.sqrt s) ∧
    0 < 1 / (2 * Real.sqrt s * (Real.sqrt (s + 1) + Real.sqrt s) ^ 2) := by
  have hH1 : 0 < 1 / H := one_div_pos.mpr hH
  have hs0 : 0 < s := lt_of_lt_of_le hH1 hs
  have ha2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs0.le
  have hb2 : (Real.sqrt (s - 1 / H)) ^ 2 = s - 1 / H := Real.sq_sqrt (by linarith)
  have hd2 : (Real.sqrt (s + 1)) ^ 2 = s + 1 := Real.sq_sqrt (by linarith)
  have hapos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hb0 : 0 ≤ Real.sqrt (s - 1 / H) := Real.sqrt_nonneg _
  have hba : Real.sqrt (s - 1 / H) ≤ Real.sqrt s := Real.sqrt_le_sqrt (by linarith)
  have had : Real.sqrt s < Real.sqrt (s + 1) := Real.sqrt_lt_sqrt hs0.le (by linarith)
  have hHinv : H * (1 / H) = 1 := mul_one_div_cancel hH.ne'
  generalize Real.sqrt s = a at *
  generalize Real.sqrt (s - 1 / H) = b at *
  generalize Real.sqrt (s + 1) = d at *
  have hX : (H * (a - b)) * (a + b) = 1 := by
    linear_combination H * ha2 - H * hb2 + hHinv
  have hXnn : 0 ≤ H * (a - b) := mul_nonneg hH.le (by linarith)
  have h1 : 1 / (2 * a) ≤ H * (a - b) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hXnn (sub_nonneg.mpr hba)]
  have hprod : (d - a) * (d + a) = 1 := by linear_combination hd2 - ha2
  have hda : 0 < d + a := by linarith
  have h2 : d - a = 1 / (d + a) := by
    rw [eq_div_iff hda.ne']
    exact hprod
  have h2a : (2 * a) ≠ 0 := (mul_pos two_pos hapos).ne'
  have hden1 : 2 * a * (d + a) ≠ 0 := (mul_pos (mul_pos two_pos hapos) hda).ne'
  have hden2 : 2 * a * (d + a) ^ 2 ≠ 0 := (mul_pos (mul_pos two_pos hapos) (pow_pos hda 2)).ne'
  have h3 : 1 / (2 * a) - 1 / (d + a) = 1 / (2 * a * (d + a) ^ 2) := by
    rw [div_sub_div _ _ h2a hda.ne', div_eq_div_iff hden1 hden2]
    linear_combination (2 * a * (d + a)) * hprod
  have hpos : 0 < 1 / (2 * a * (d + a) ^ 2) :=
    one_div_pos.mpr (mul_pos (mul_pos two_pos hapos) (pow_pos hda 2))
  constructor
  · linarith
  · exact hpos

/-- Scope: strict gap of the drift lemma with explicit constant depending only on `B`,
for all `0 < 1/H ≤ s ≤ B` (including `s = 1/H`), `B ≥ 1`. -/
theorem drift_gap {H s B : ℝ} (hB : 1 ≤ B) (hH : 0 < H) (hs1 : 1 / H ≤ s) (hs2 : s ≤ B) :
    H * (Real.sqrt s - Real.sqrt (s - 1 / H)) - (Real.sqrt (s + 1) - Real.sqrt s)
      ≥ 1 / (8 * (Real.sqrt (B + 1)) ^ 3) := by
  obtain ⟨hg, -⟩ := gap_explicit hH hs1
  have hH1 : 0 < 1 / H := one_div_pos.mpr hH
  have hs0 : 0 < s := lt_of_lt_of_le hH1 hs1
  have hapos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have haR : Real.sqrt s ≤ Real.sqrt (B + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdR : Real.sqrt (s + 1) ≤ Real.sqrt (B + 1) := Real.sqrt_le_sqrt (by linarith)
  have hd0 : 0 ≤ Real.sqrt (s + 1) := Real.sqrt_nonneg _
  have hR0 : 0 ≤ Real.sqrt (B + 1) := Real.sqrt_nonneg _
  have hsum : Real.sqrt (s + 1) + Real.sqrt s ≤ 2 * Real.sqrt (B + 1) := by linarith
  have e1 := mul_le_mul hsum hsum (by linarith) (by linarith)
  have e2 := mul_le_mul haR e1 (mul_nonneg (by linarith) (by linarith)) hR0
  have hle : 2 * Real.sqrt s * (Real.sqrt (s + 1) + Real.sqrt s) ^ 2
      ≤ 8 * (Real.sqrt (B + 1)) ^ 3 := by
    have r1 : 2 * Real.sqrt s * (Real.sqrt (s + 1) + Real.sqrt s) ^ 2
        = 2 * (Real.sqrt s * ((Real.sqrt (s + 1) + Real.sqrt s) *
            (Real.sqrt (s + 1) + Real.sqrt s))) := by ring
    have r2 : 8 * (Real.sqrt (B + 1)) ^ 3
        = 2 * (Real.sqrt (B + 1) * ((2 * Real.sqrt (B + 1)) * (2 * Real.sqrt (B + 1)))) := by
      ring
    rw [r1, r2]
    linarith
  have hposden : 0 < 2 * Real.sqrt s * (Real.sqrt (s + 1) + Real.sqrt s) ^ 2 :=
    mul_pos (mul_pos two_pos hapos) (pow_pos (by linarith) 2)
  have := one_div_le_one_div_of_le hposden hle
  linarith

/-- The endpoint case `s = 1/H`. -/
theorem drift_gap_at_inverse {H B : ℝ} (hB : 1 ≤ B) (hH : 0 < H) (hHB : 1 / H ≤ B) :
    H * Real.sqrt (1 / H) - (Real.sqrt (1 / H + 1) - Real.sqrt (1 / H))
      ≥ 1 / (8 * (Real.sqrt (B + 1)) ^ 3) := by
  have := drift_gap hB hH (le_refl (1 / H)) hHB
  rwa [sub_self, Real.sqrt_zero, sub_zero] at this

/-- Scope: for all `s ≥ 0` (positive part version), `V_H^*(s) - U(s) ≥ -1`. -/
theorem gap_ge_neg_one {H s : ℝ} (hH : 0 < H) (hs : 0 ≤ s) : -1 ≤ V H s - U s := by
  unfold V U
  by_cases h : s < 1 / H
  · rw [max_eq_right (by linarith), Real.sqrt_zero]
    have ha0 := Real.sqrt_nonneg s
    have hd : Real.sqrt (s + 1) ≤ Real.sqrt s + 1 := by
      calc Real.sqrt (s + 1) ≤ Real.sqrt ((Real.sqrt s + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt hs])
        _ = Real.sqrt s + 1 := Real.sqrt_sq (by linarith)
    have hm := mul_nonneg hH.le ha0
    linarith
  · push_neg at h
    rw [max_eq_left (by linarith)]
    have hg := gap_explicit hH h
    linarith [hg.1, hg.2]

/-- Scope: weighted contradiction. Nonnegative weights `w` on points `s ≥ 0`, low tail
(`s < 1/H`) of mass `≤ ε`, mass `≥ m` on `[1/H, B]`, and the two comparison bounds with
additive errors `e₁, e₂` force `κ_B m - ε ≤ e₁ + e₂`. -/
theorem weighted_bound {ι : Type*} (S : Finset ι) (w s : ι → ℝ) {H B Δ e₁ e₂ ε m : ℝ}
    (hB : 1 ≤ B) (hH : 0 < H) (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∀ i ∈ S, 0 ≤ s i)
    (hlow : ∑ i ∈ S.filter (fun i => s i < 1 / H), w i ≤ ε)
    (hmass : m ≤ ∑ i ∈ S.filter (fun i => 1 / H ≤ s i ∧ s i ≤ B), w i)
    (hupper : Δ ≤ ∑ i ∈ S, w i * U (s i) + e₁)
    (hlower : ∑ i ∈ S, w i * V H (s i) - e₂ ≤ Δ) :
    kappa B * m - ε ≤ e₁ + e₂ := by
  have hk : 0 ≤ kappa B := by
    unfold kappa
    have hR : 0 < Real.sqrt (B + 1) := Real.sqrt_pos.mpr (by linarith)
    exact (one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hR 3))).le
  have key : ∀ i ∈ S,
      kappa B * (if 1 / H ≤ s i ∧ s i ≤ B then w i else 0) - (if s i < 1 / H then w i else 0)
        ≤ w i * V H (s i) - w i * U (s i) := by
    intro i hi
    have hwi := hw i hi
    by_cases hl : s i < 1 / H
    · have hng : ¬ (1 / H ≤ s i ∧ s i ≤ B) := fun h => by linarith [h.1]
      rw [if_neg hng, if_pos hl]
      have := mul_le_mul_of_nonneg_left (gap_ge_neg_one hH (hs i hi)) hwi
      linarith
    · rw [if_neg hl]
      push_neg at hl
      by_cases hb : s i ≤ B
      · rw [if_pos ⟨hl, hb⟩]
        have hg := drift_gap hB hH hl hb
        have hVU : kappa B ≤ V H (s i) - U (s i) := by
          unfold V U kappa
          rw [max_eq_left (by linarith)]
          linarith
        have := mul_le_mul_of_nonneg_left hVU hwi
        linarith
      · rw [if_neg (fun h => hb h.2)]
        have hg := gap_explicit hH hl
        have hVU : 0 ≤ V H (s i) - U (s i) := by
          unfold V U
          rw [max_eq_left (by linarith)]
          linarith [hg.1, hg.2]
        have := mul_nonneg hwi hVU
        linarith
  have f1 : ∑ i ∈ S.filter (fun i => s i < 1 / H), w i
      = ∑ i ∈ S, (if s i < 1 / H then w i else 0) := by
    rw [Finset.sum_filter]
  have f2 : ∑ i ∈ S.filter (fun i => 1 / H ≤ s i ∧ s i ≤ B), w i
      = ∑ i ∈ S, (if 1 / H ≤ s i ∧ s i ≤ B then w i else 0) := by
    rw [Finset.sum_filter]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have e : ∑ i ∈ S, kappa B * (if 1 / H ≤ s i ∧ s i ≤ B then w i else 0)
      = kappa B * ∑ i ∈ S, (if 1 / H ≤ s i ∧ s i ≤ B then w i else 0) := by
    rw [Finset.mul_sum]
  rw [e] at hsum
  rw [f1] at hlow
  rw [f2] at hmass
  have := mul_le_mul_of_nonneg_left hmass hk
  linarith

/-- Scope: the contradiction form as in the manuscript, with a cutoff `c ≥ 1/H`:
small low tail below `c`, mass on `[c, B]`, two additive errors; a strict margin
`e₁ + e₂ < κ_B m - ε` is impossible. -/
theorem weighted_contradiction {ι : Type*} (S : Finset ι) (w s : ι → ℝ)
    {H B c Δ e₁ e₂ ε m : ℝ}
    (hB : 1 ≤ B) (hH : 0 < H) (hc : 1 / H ≤ c)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∀ i ∈ S, 0 ≤ s i)
    (hlow : ∑ i ∈ S.filter (fun i => s i < c), w i ≤ ε)
    (hmass : m ≤ ∑ i ∈ S.filter (fun i => c ≤ s i ∧ s i ≤ B), w i)
    (hupper : Δ ≤ ∑ i ∈ S, w i * U (s i) + e₁)
    (hlower : ∑ i ∈ S, w i * V H (s i) - e₂ ≤ Δ)
    (hgap : e₁ + e₂ < kappa B * m - ε) : False := by
  have hlow' : ∑ i ∈ S.filter (fun i => s i < 1 / H), w i ≤ ε := by
    have hsub : S.filter (fun i => s i < 1 / H) ⊆ S.filter (fun i => s i < c) := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by linarith [hi.2]⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)
    linarith
  have hmass' : m ≤ ∑ i ∈ S.filter (fun i => 1 / H ≤ s i ∧ s i ≤ B), w i := by
    have hsub : S.filter (fun i => c ≤ s i ∧ s i ≤ B)
        ⊆ S.filter (fun i => 1 / H ≤ s i ∧ s i ≤ B) := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by linarith [hi.2.1], hi.2.2⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)
    linarith
  have := weighted_bound S w s hB hH hw hs hlow' hmass' hupper hlower
  linarith

end GowersGap

#print axioms GowersGap.drift_gap
#print axioms GowersGap.drift_gap_at_inverse
#print axioms GowersGap.gap_ge_neg_one
#print axioms GowersGap.weighted_bound
#print axioms GowersGap.weighted_contradiction
