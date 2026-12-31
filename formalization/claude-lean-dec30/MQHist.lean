import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQHist: from histograms to spatial overlap (profile:bincompare)

Setting: `p q : Γ → ℝ` are probability weights on a finite type `Γ`. The maps
`f g : Γ → ℤ` are integer bin labels. The histogram of `(p, f)` is the grouped sum
`hist p f k = ∑_{f γ = k} p γ`.

Two inputs are taken as explicit hypotheses, as the task permits.
* The pointwise far-bin estimate (`hfar`). When the bins differ by more than `b`,
  the smaller weight is at most `2^{-b}` times the larger one.
* The bound `δ + ρ + ρ'` on every shifted histogram overlap with offset `|d| ≤ b`
  (`hov`). In the manuscript this follows from translation invariance of the label
  sets `C_j` and from the `ℓ₁` errors. That background lies outside this module.

The grouping inequality is proved here and is not assumed. For each signed offset
`d`, the sum of minima over the points with `g γ - f γ = d` is at most the overlap
of `hist p f` with `hist q g` shifted by `d`.
-/

namespace MQHist

open Finset

variable {Γ : Type*} [Fintype Γ]

/-- Histogram via grouped sums. -/
noncomputable def hist (p : Γ → ℝ) (f : Γ → ℤ) (k : ℤ) : ℝ :=
  ∑ γ ∈ univ.filter (fun γ => f γ = k), p γ

/-- The histogram vanishes outside the finite support `univ.image f`. -/
lemma hist_eq_zero (p : Γ → ℝ) (f : Γ → ℤ) {k : ℤ} (hk : k ∉ univ.image f) :
    hist p f k = 0 := by
  unfold hist
  apply Finset.sum_eq_zero
  intro γ hγ
  exfalso
  apply hk
  rw [Finset.mem_filter] at hγ
  exact Finset.mem_image.mpr ⟨γ, Finset.mem_univ _, hγ.2⟩

/-- Overlap of `hist p f` with `hist q g` shifted by the signed offset `d`, namely
`∑_k min (hist p f k) (hist q g (k + d))`. The sum is over `univ.image f`. Outside
that set `hist p f k = 0` by `hist_eq_zero`, so each omitted term is `min 0 (·) ≤ 0`.
Hence this agrees with the full sum over `ℤ` when weights are nonnegative. -/
noncomputable def shiftOverlap (p q : Γ → ℝ) (f g : Γ → ℤ) (d : ℤ) : ℝ :=
  ∑ k ∈ univ.image f, min (hist p f k) (hist q g (k + d))

/-- Grouping inequality (proved, not assumed). -/
theorem grouping (p q : Γ → ℝ) (hp : ∀ γ, 0 ≤ p γ) (hq : ∀ γ, 0 ≤ q γ)
    (f g : Γ → ℤ) (d : ℤ) :
    ∑ γ ∈ univ.filter (fun γ => g γ - f γ = d), min (p γ) (q γ)
      ≤ shiftOverlap p q f g d := by
  unfold shiftOverlap
  have hmaps : ∀ γ ∈ univ.filter (fun γ => g γ - f γ = d), f γ ∈ univ.image f :=
    fun γ _ => Finset.mem_image_of_mem f (Finset.mem_univ γ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro k _
  apply le_min
  · unfold hist
    calc ∑ γ ∈ (univ.filter (fun γ => g γ - f γ = d)).filter (fun γ => f γ = k),
            min (p γ) (q γ)
        ≤ ∑ γ ∈ (univ.filter (fun γ => g γ - f γ = d)).filter (fun γ => f γ = k), p γ :=
          Finset.sum_le_sum (fun γ _ => min_le_left _ _)
      _ ≤ ∑ γ ∈ univ.filter (fun γ => f γ = k), p γ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro γ hγ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
            exact hγ.2
          · intro γ _ _
            exact hp γ
  · unfold hist
    calc ∑ γ ∈ (univ.filter (fun γ => g γ - f γ = d)).filter (fun γ => f γ = k),
            min (p γ) (q γ)
        ≤ ∑ γ ∈ (univ.filter (fun γ => g γ - f γ = d)).filter (fun γ => f γ = k), q γ :=
          Finset.sum_le_sum (fun γ _ => min_le_right _ _)
      _ ≤ ∑ γ ∈ univ.filter (fun γ => g γ = k + d), q γ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro γ hγ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
            obtain ⟨h1, h2⟩ := hγ
            omega
          · intro γ _ _
            exact hq γ

-- Scope: inequality (profile:bincompare). The far-bin pointwise estimate and the
-- shifted-overlap bounds are hypotheses. The grouping step is proved above.
theorem bincompare (p q : Γ → ℝ) (hp : ∀ γ, 0 ≤ p γ) (hq : ∀ γ, 0 ≤ q γ)
    (hp1 : ∑ γ, p γ = 1) (hq1 : ∑ γ, q γ = 1)
    (f g : Γ → ℤ) (b : ℕ) (_hb : 1 ≤ b) (δ ρ ρ' : ℝ)
    (hfar : ∀ γ, (b : ℤ) < |f γ - g γ| →
      min (p γ) (q γ) ≤ max (p γ) (q γ) / 2 ^ b)
    (hov : ∀ d : ℤ, -(b : ℤ) ≤ d → d ≤ b → shiftOverlap p q f g d ≤ δ + ρ + ρ') :
    ∑ γ, min (p γ) (q γ) ≤ 2 / 2 ^ b + (2 * b + 1) * (δ + ρ + ρ') := by
  have hpos : (0 : ℝ) < 2 ^ b := pow_pos (by norm_num) b
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun γ => (b : ℤ) < |f γ - g γ|)
    (fun γ => min (p γ) (q γ))]
  have h1 : ∑ γ ∈ univ.filter (fun γ => (b : ℤ) < |f γ - g γ|), min (p γ) (q γ)
      ≤ 2 / 2 ^ b := by
    calc ∑ γ ∈ univ.filter (fun γ => (b : ℤ) < |f γ - g γ|), min (p γ) (q γ)
        ≤ ∑ γ ∈ univ.filter (fun γ => (b : ℤ) < |f γ - g γ|), max (p γ) (q γ) / 2 ^ b :=
          Finset.sum_le_sum (fun γ hγ => hfar γ (Finset.mem_filter.mp hγ).2)
      _ ≤ ∑ γ ∈ univ.filter (fun γ => (b : ℤ) < |f γ - g γ|), (p γ + q γ) / 2 ^ b := by
          apply Finset.sum_le_sum
          intro γ _
          have hm : max (p γ) (q γ) ≤ p γ + q γ :=
            max_le (by linarith [hq γ]) (by linarith [hp γ])
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (le_of_lt hpos))
      _ ≤ ∑ γ, (p γ + q γ) / 2 ^ b := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro γ _ _
          rw [div_eq_mul_inv]
          exact mul_nonneg (by linarith [hp γ, hq γ]) (inv_nonneg.mpr (le_of_lt hpos))
      _ = 2 / 2 ^ b := by
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_add_distrib, hp1, hq1]
          norm_num
  have hmaps : ∀ γ ∈ univ.filter (fun γ => ¬ (b : ℤ) < |f γ - g γ|),
      (fun γ => g γ - f γ) γ ∈ Finset.Icc (-(b : ℤ)) b := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hγ
    rw [abs_le] at hγ
    rw [Finset.mem_Icc]
    show -(b : ℤ) ≤ g γ - f γ ∧ g γ - f γ ≤ (b : ℤ)
    obtain ⟨h1, h2⟩ := hγ
    constructor <;> omega
  have h2 : ∑ γ ∈ univ.filter (fun γ => ¬ (b : ℤ) < |f γ - g γ|), min (p γ) (q γ)
      ≤ (2 * b + 1) * (δ + ρ + ρ') := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ d ∈ Finset.Icc (-(b : ℤ)) b,
          ∑ γ ∈ (univ.filter (fun γ => ¬ (b : ℤ) < |f γ - g γ|)).filter
              (fun γ => g γ - f γ = d), min (p γ) (q γ)
        ≤ ∑ d ∈ Finset.Icc (-(b : ℤ)) b, (δ + ρ + ρ') := by
          apply Finset.sum_le_sum
          intro d hd
          rw [Finset.mem_Icc] at hd
          calc _ ≤ ∑ γ ∈ univ.filter (fun γ => g γ - f γ = d), min (p γ) (q γ) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro γ hγ
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
                  exact hγ.2
                · intro γ _ _
                  exact le_min (hp γ) (hq γ)
            _ ≤ shiftOverlap p q f g d := grouping p q hp hq f g d
            _ ≤ δ + ρ + ρ' := hov d hd.1 hd.2
      _ = (2 * b + 1) * (δ + ρ + ρ') := by
          rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
          have hc : ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 := by omega
          rw [hc]
          push_cast
          ring
  linarith [h1, h2]

-- Scope: set separation consequence. With `2/2^b ≤ s/2`, `δ ≤ s/(6(2b+1))` and
-- `ρ, ρ' ≤ δ`, the set `A = {p ≤ q}` satisfies `p(A) ≤ s` and `q(Aᶜ) ≤ s`.
theorem separation (p q : Γ → ℝ) (hp : ∀ γ, 0 ≤ p γ) (hq : ∀ γ, 0 ≤ q γ)
    (hp1 : ∑ γ, p γ = 1) (hq1 : ∑ γ, q γ = 1)
    (f g : Γ → ℤ) (b : ℕ) (hb : 1 ≤ b) (δ ρ ρ' : ℝ)
    (hfar : ∀ γ, (b : ℤ) < |f γ - g γ| →
      min (p γ) (q γ) ≤ max (p γ) (q γ) / 2 ^ b)
    (hov : ∀ d : ℤ, -(b : ℤ) ≤ d → d ≤ b → shiftOverlap p q f g d ≤ δ + ρ + ρ')
    (s : ℝ) (hbs : 2 / 2 ^ b ≤ s / 2) (hδ : δ ≤ s / (6 * (2 * b + 1)))
    (hρ : ρ ≤ δ) (hρ' : ρ' ≤ δ) :
    ∑ γ ∈ univ.filter (fun γ => p γ ≤ q γ), p γ ≤ s ∧
      ∑ γ ∈ univ.filter (fun γ => ¬ p γ ≤ q γ), q γ ≤ s := by
  have htot := bincompare p q hp hq hp1 hq1 f g b hb δ ρ ρ' hfar hov
  have hsplit : ∑ γ ∈ univ.filter (fun γ => p γ ≤ q γ), p γ
      + ∑ γ ∈ univ.filter (fun γ => ¬ p γ ≤ q γ), q γ = ∑ γ, min (p γ) (q γ) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun γ => p γ ≤ q γ)
      (fun γ => min (p γ) (q γ))]
    congr 1
    · apply Finset.sum_congr rfl
      intro γ hγ
      rw [Finset.mem_filter] at hγ
      exact (min_eq_left hγ.2).symm
    · apply Finset.sum_congr rfl
      intro γ hγ
      rw [Finset.mem_filter] at hγ
      exact (min_eq_right (le_of_lt (not_le.mp hγ.2))).symm
  have hB : (0 : ℝ) < 6 * (2 * b + 1) := by positivity
  have hδ' : δ * (6 * (2 * b + 1)) ≤ s := (le_div_iff₀ hB).mp hδ
  have hB' : (0 : ℝ) ≤ 2 * b + 1 := by positivity
  have hm : (2 * b + 1 : ℝ) * (δ + ρ + ρ') ≤ (2 * b + 1) * (3 * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hB'
  have hle : ∑ γ, min (p γ) (q γ) ≤ s := by nlinarith
  have hA : 0 ≤ ∑ γ ∈ univ.filter (fun γ => p γ ≤ q γ), p γ :=
    Finset.sum_nonneg (fun γ _ => hp γ)
  have hAc : 0 ≤ ∑ γ ∈ univ.filter (fun γ => ¬ p γ ≤ q γ), q γ :=
    Finset.sum_nonneg (fun γ _ => hq γ)
  constructor <;> linarith

end MQHist

#print axioms MQHist.grouping
#print axioms MQHist.bincompare
#print axioms MQHist.separation
