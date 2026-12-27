import Cube.DensityEstimate
import Cube.Upper

/-! The two-sided estimate. The lower bound has the explicitly isolated
random-sign hypotheses from the cited literature. -/

namespace Cube

open Finset Filter

noncomputable section

/-- Precisely the normalized inputs used from the three cited statements
of Xie. Dimension is the size of the real coordinate set. -/
def SignInput : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I),
      Fintype.card I = n → SignEstimates (normals x) n η

theorem chamber_minCard {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (x : I) (L : ℕ)
    (ht : (normals x).card.choose (Fintype.card I - 1) ≤ (chambers (normals x)).card)
    (hd : 8 * densePairs (normals x) (Fintype.card I * L) ≤
      (normals x).card.choose (Fintype.card I - 1)) :
    (2^(Fintype.card I - 1)).choose (Fintype.card I - 1) ≤
      2 * (minCard I * 2^(Fintype.card I * L + 2 * Fintype.card I)) := by
  have hh := ht.trans (minCard_count x (Fintype.card I * L))
  rw [card_normals] at hh hd
  omega

theorem choose_lower {n L m : ℕ} (hn : 0 < n)
    (hc : (2^(n-1)).choose (n-1) ≤ 2 * (m * 2^(n*L + 2*n))) :
    (2^n)^n ≤ (16 * 2^(L+2) * n)^n * m := by
  have hf : (n-1).factorial ≤ n^n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (Nat.sub_le n 1) _).trans
      (Nat.pow_le_pow_right hn (Nat.sub_le _ _)))
  have he : 2^(n*L+2*n) = (2^(L+2))^n := by
    rw [← pow_mul]
    congr 1
    ring
  rw [he] at hc
  have hp := Table.factorial_ratio (j := n-1) (by omega : n-1 < n)
  calc
    _ = (2^(n-1))^n * 2^n := by
      rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel hn]
    _ ≤ (4^n * (n^n * (2 * (m * (2^(L+2))^n)))) * 2^n :=
      Nat.mul_le_mul_right _ (hp.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hf hc)))
    _ ≤ (4^n * (n^n * (2^n * (m * (2^(L+2))^n)))) * 2^n := by
      have hh : 2 ≤ 2^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)))
    _ = _ := by
      rw [mul_pow, mul_pow, show 16 = 4*2*2 from rfl, mul_pow, mul_pow]
      ring

def lowerConstant (L : ℕ) : ℝ := 1 / (16 * (2 : ℝ)^(L+2))

theorem minCard_lower_of_count {n L m : ℕ} (hn : 0 < n)
    (hc : (2^(n-1)).choose (n-1) ≤ 2 * (m * 2^(n*L + 2*n))) :
    (lowerConstant L * 2^n / n)^n ≤ (m : ℝ) := by
  have hh : ((2 : ℝ)^n)^n ≤ ((16 : ℝ) * 2^(L+2) * n)^n * m := by
    exact_mod_cast choose_lower hn hc
  rw [lowerConstant, one_div, inv_mul_eq_div, ← div_mul_eq_div_div, div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm (m : ℝ)]
  exact hh

/-- Main two-sided cardinality conclusion. -/
theorem sizes (h : SignInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] [Nonempty I],
      Fintype.card I = n →
      (c * 2^n / n)^n ≤ (minCard I : ℝ) ∧
        (minCard I : ℝ) ≤ (40 * ((2 : ℝ)^n / Real.sqrt n))^n := by
  classical
  obtain ⟨η, hη, hη', he⟩ := h
  obtain ⟨L, hl⟩ := eventual_eighth hη hη'
  refine ⟨lowerConstant L, by unfold lowerConstant; positivity, ?_⟩
  filter_upwards [he, hl] with n he hl
  intro I f hI hn
  obtain ⟨x⟩ := hI
  subst n
  letI : Nonempty I := ⟨x⟩
  have hx := he I x rfl
  have hd := hl I x rfl hx
  exact ⟨minCard_lower_of_count Fintype.card_pos (chamber_minCard x L hx.total hd),
    minCard_upper I⟩

end
end Cube
