import Borel.Scale
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The countable family of scales used to repair the defect

All dilations and their inverses preserve Haar nullity. They can therefore
be included in a single countable saturation before the number of labels
is chosen. Conjugation keeps each piece movement in the proper motion group.
-/

open Set Function MeasureTheory
open scoped Pointwise

namespace BorelRepair

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]

/-- At step n, all lengths are multiplied by 5⁻ⁿ. -/
noncomputable def tower (n : ℕ) : X ≃ᵐ X :=
  dilate X (show ((5 : ℝ)⁻¹) ^ n ≠ 0 by positivity)

variable {X}

@[simp] theorem tower_apply (n : ℕ) (x : X) :
    tower X n x = ((5 : ℝ)⁻¹) ^ n • x := rfl

@[simp] theorem tower_symm_apply (n : ℕ) (x : X) :
    (tower X n).symm x = (5 : ℝ) ^ n • x := by
  simp [tower]

theorem tower_conjugate (n : ℕ) (f : X → X) (hf : (properMotions X).allow f) :
    (properMotions X).allow (tower X n ∘ f ∘ (tower X n).symm) :=
  proper_conjugate (show ((5 : ℝ)⁻¹) ^ n ≠ 0 by positivity) f hf

theorem tower_bounded (n : ℕ) (S : Set X) (hS : Bornology.IsBounded S) :
    Bornology.IsBounded ((tower X n).symm '' S) := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨‖(5 : ℝ) ^ n‖ * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [tower_symm_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg _)

theorem tower_shrinks {Q : Set X} (hQ : Bornology.IsBounded Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ x ∈ tower X n '' Q, ∀ y ∈ tower X n '' Q, dist x y < ε := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hQ
  have hc : 0 < max (1 : ℝ) C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hc)
    (show (5 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨n, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [tower_apply, tower_apply, dist_smul₀, Real.norm_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((hC hx hy).trans (le_max_right _ _)) (by positivity)) ((lt_div_iff₀ hc).mp hn)

variable [FiniteDimensional ℝ X] (μ : Measure X) [μ.IsAddHaarMeasure]

theorem tower_null (n : ℕ) (S : Set X) (hS : μ S = 0) : μ (tower X n '' S) = 0 := by
  change μ (((5 : ℝ)⁻¹) ^ n • S) = 0
  rw [Measure.addHaar_smul, hS, mul_zero]

theorem tower_symm_null (n : ℕ) (S : Set X) (hS : μ S = 0) :
    μ ((tower X n).symm '' S) = 0 := by
  change μ (((5 : ℝ)⁻¹ ^ n)⁻¹ • S) = 0
  rw [Measure.addHaar_smul, hS, mul_zero]

end BorelRepair
