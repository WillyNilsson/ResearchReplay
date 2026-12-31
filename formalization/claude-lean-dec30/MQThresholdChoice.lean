-- Simultaneous parameter selection for all natural labels: explicit thresholds
-- η, α, s, ρ, δ and integers b, together with the derived spatial budget.
-- Only finite geometric sums and the unboundedness of 2^n are used.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MQThresholdChoice

/-- Finite geometric sum: `∑_{h<n} (1/2)^(h+1) = 1 - (1/2)^n`. -/
theorem geom_half (n : ℕ) :
    ∑ h ∈ Finset.range n, (1/2:ℝ)^(h+1) = 1 - (1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

-- Scope: given A ≥ 1, K_h ≥ 0, ξ_h > 0 (all h : ℕ), we construct positive
-- η_h, α_h, s_h, δ_h, ρ_j and integers b_h ≥ 1 such that
--   ∑_{h≤j} η_h < 1/1600 for every j,
--   2*A*K_h*α_h ≤ ξ_h/2,  √(2 s_h) ≤ α_h η_h / 2,
--   2/2^{b_h} ≤ s_h/2,  (2 b_h + 1)*3*δ_h ≤ s_h/2,
--   ρ_j ≤ α_h η_h/2 and ρ_j ≤ δ_h for all h ≤ j,
-- and deduce the spatial budget (ρ_j + √(2 s_h))/α_h ≤ η_h for all h ≤ j.
theorem threshold_choice (A : ℝ) (hA : 1 ≤ A) (K ξ : ℕ → ℝ)
    (hK : ∀ h, 0 ≤ K h) (hξ : ∀ h, 0 < ξ h) :
    ∃ (η α s ρ δ : ℕ → ℝ) (b : ℕ → ℕ),
      (∀ h, 0 < η h) ∧ (∀ h, 0 < α h) ∧ (∀ h, 0 < s h) ∧ (∀ j, 0 < ρ j) ∧
      (∀ h, 0 < δ h) ∧ (∀ h, 1 ≤ b h) ∧
      (∀ j, ∑ h ∈ Finset.range (j+1), η h < 1/1600) ∧
      (∀ h, 2 * A * K h * α h ≤ ξ h / 2) ∧
      (∀ h, Real.sqrt (2 * s h) ≤ α h * η h / 2) ∧
      (∀ h, 2 / (2:ℝ)^(b h) ≤ s h / 2) ∧
      (∀ h, (2 * (b h : ℝ) + 1) * 3 * δ h ≤ s h / 2) ∧
      (∀ j h, h ≤ j → ρ j ≤ α h * η h / 2 ∧ ρ j ≤ δ h) ∧
      (∀ j h, h ≤ j → (ρ j + Real.sqrt (2 * s h)) / α h ≤ η h) := by
  -- η_h = (1/3200) (1/2)^(h+1)
  obtain ⟨η, hηdef⟩ : ∃ η : ℕ → ℝ, ∀ h, η h = (1/3200) * (1/2:ℝ)^(h+1) :=
    ⟨fun h => (1/3200) * (1/2:ℝ)^(h+1), fun h => rfl⟩
  have hηpos : ∀ h, 0 < η h := fun h => by
    rw [hηdef]; exact mul_pos (by norm_num) (pow_pos (by norm_num) _)
  have hsum : ∀ j, ∑ h ∈ Finset.range (j+1), η h < 1/1600 := by
    intro j
    have e : ∑ h ∈ Finset.range (j+1), η h = (1/3200) * (1 - (1/2:ℝ)^(j+1)) := by
      rw [← geom_half, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun h _ => hηdef h)
    rw [e]
    have := pow_pos (by norm_num : (0:ℝ) < 1/2) (j+1)
    linarith
  -- α_h = ξ_h / (4 A (K_h + 1))
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, ∀ h, α h = ξ h / (4 * A * (K h + 1)) :=
    ⟨fun h => ξ h / (4 * A * (K h + 1)), fun h => rfl⟩
  have hD : ∀ h, 0 < 4 * A * (K h + 1) := fun h =>
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith [hK h])
  have hαpos : ∀ h, 0 < α h := fun h => by
    rw [hαdef]; exact div_pos (hξ h) (hD h)
  have hαK : ∀ h, 2 * A * K h * α h ≤ ξ h / 2 := by
    intro h
    have e : α h * (4 * A * (K h + 1)) = ξ h := by
      rw [hαdef]; exact div_mul_cancel₀ _ (ne_of_gt (hD h))
    have p : 0 < A * α h := mul_pos (by linarith) (hαpos h)
    nlinarith [e, p]
  -- c_h = α_h η_h / 2
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, ∀ h, c h = α h * η h / 2 :=
    ⟨fun h => α h * η h / 2, fun h => rfl⟩
  have hcpos : ∀ h, 0 < c h := fun h => by
    rw [hcdef]; exact div_pos (mul_pos (hαpos h) (hηpos h)) (by norm_num)
  -- s_h = c_h^2 / 2
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, ∀ h, s h = c h ^ 2 / 2 :=
    ⟨fun h => c h ^ 2 / 2, fun h => rfl⟩
  have hspos : ∀ h, 0 < s h := fun h => by
    rw [hsdef]; exact div_pos (pow_pos (hcpos h) 2) (by norm_num)
  have hsqrt : ∀ h, Real.sqrt (2 * s h) = c h := by
    intro h
    rw [hsdef, show 2 * (c h ^ 2 / 2) = c h ^ 2 by ring]
    exact Real.sqrt_sq (le_of_lt (hcpos h))
  -- integers b_h ≥ 1 with 2/2^b_h ≤ s_h/2, from growth of 2^n
  have hb : ∀ h, ∃ n : ℕ, 1 ≤ n ∧ 2 / (2:ℝ)^n ≤ s h / 2 := by
    intro h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 / s h) (by norm_num : (1:ℝ) < 2)
    have hP : (0:ℝ) < 2^n := pow_pos (by norm_num) n
    have h4 : 4 < 2^n * s h := (div_lt_iff₀ (hspos h)).mp hn
    refine ⟨n+1, by omega, ?_⟩
    rw [pow_succ, div_le_iff₀ (by linarith)]
    nlinarith
  choose b hb1 hb2 using hb
  -- δ_h = s_h / (6 (2 b_h + 1))
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, ∀ h, δ h = s h / (6 * (2 * (b h : ℝ) + 1)) :=
    ⟨fun h => s h / (6 * (2 * (b h : ℝ) + 1)), fun h => rfl⟩
  have hδD : ∀ h, (0:ℝ) < 6 * (2 * (b h : ℝ) + 1) := fun h => by
    have : (0:ℝ) ≤ (b h : ℝ) := Nat.cast_nonneg _
    linarith
  have hδpos : ∀ h, 0 < δ h := fun h => by
    rw [hδdef]; exact div_pos (hspos h) (hδD h)
  have hδeq : ∀ h, (2 * (b h : ℝ) + 1) * 3 * δ h ≤ s h / 2 := by
    intro h
    have e : δ h * (6 * (2 * (b h : ℝ) + 1)) = s h := by
      rw [hδdef]; exact div_mul_cancel₀ _ (ne_of_gt (hδD h))
    nlinarith [e]
  -- ρ_j: a positive lower bound of min(c_h, δ_h) over h ≤ j
  have hr : ∀ j, ∃ r : ℝ, 0 < r ∧ ∀ h, h ≤ j → r ≤ min (c h) (δ h) := by
    intro j
    induction j with
    | zero =>
      refine ⟨min (c 0) (δ 0), lt_min (hcpos 0) (hδpos 0), fun h hh => ?_⟩
      obtain rfl : h = 0 := by omega
      exact le_rfl
    | succ j ih =>
      obtain ⟨r, hr, hle⟩ := ih
      refine ⟨min r (min (c (j+1)) (δ (j+1))),
        lt_min hr (lt_min (hcpos _) (hδpos _)), fun h hh => ?_⟩
      rcases Nat.lt_or_ge h (j+1) with h1 | h1
      · exact (min_le_left _ _).trans (hle h (by omega))
      · obtain rfl : h = j+1 := by omega
        exact min_le_right _ _
  choose ρ hρpos hρle using hr
  refine ⟨η, α, s, ρ, δ, b, hηpos, hαpos, hspos, hρpos, hδpos, hb1, hsum, hαK,
    ?_, hb2, hδeq, ?_, ?_⟩
  · intro h
    rw [hsqrt, hcdef]
  · intro j h hh
    have := hρle j h hh
    rw [← hcdef]
    exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
  · intro j h hh
    have := (hρle j h hh).trans (min_le_left _ _)
    rw [div_le_iff₀ (hαpos h), hsqrt]
    rw [hcdef] at this ⊢
    linarith

end MQThresholdChoice

-- Principal theorem: simultaneous threshold selection with spatial budget.
#print axioms MQThresholdChoice.threshold_choice
