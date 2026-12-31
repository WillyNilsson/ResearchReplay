import MaureySlotPairing
import MaureyTrials

open scoped BigOperators

namespace Maurey

variable {Ω I E : Type*} [Fintype Ω] [Fintype I]

/-- The second products of the coefficients agree with those of independent
fair signs. Neither a Gaussian law nor independence is needed for the
bilinear pairing calculation. -/
def IdentityCovariance [DecidableEq I] (law : FiniteLaw Ω) (sample : Ω → I → ℝ) : Prop :=
  ∀ i j, law.mean (fun t => sample t i * sample t j) = if i = j then 1 else 0

section LinearCombination

variable [AddCommGroup E] [Module ℝ E]

/-- The linear map assembling an array with scalar coefficients. -/
noncomputable def linearCombination (u : I → E) : (I → ℝ) →ₗ[ℝ] E :=
  ∑ i, (LinearMap.proj i).smulRight (u i)

@[simp] theorem linearCombination_apply (u : I → E) (v : I → ℝ) :
    linearCombination u v = ∑ i, v i • u i := by
  simp [linearCombination]

end LinearCombination

section Pairing

variable [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pairing_expand (u : I → E) (g : I → E →L[ℝ] ℝ) (v : I → ℝ) :
    linearCombination g v (linearCombination u v) =
      ∑ i, ∑ j, (v i * v j) * g i (u j) := by
  simp only [linearCombination_apply, sum_apply, smul_apply, map_sum,
    map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Cancellation of the off-diagonal terms leaves the trace of the
primal/dual pairing matrix. -/
theorem mean_pairing_eq_trace (law : FiniteLaw Ω) (sample : Ω → I → ℝ)
    (hcov : IdentityCovariance law sample) (u : I → E) (g : I → E →L[ℝ] ℝ) :
    law.mean (fun t => linearCombination g (sample t) (linearCombination u (sample t))) =
      ∑ i, g i (u i) := by
  simp only [pairing_expand, FiniteLaw.mean]
  calc
    (∑ t, law.weight t * ∑ i, ∑ j, (sample t i * sample t j) * g i (u j)) =
        ∑ i, ∑ j, ∑ t, (law.weight t * (sample t i * sample t j)) * g i (u j) := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_mul]
      change (∑ i, ∑ j, law.mean (fun t => sample t i * sample t j) * g i (u j)) = _
      unfold IdentityCovariance at hcov
      simp [hcov, ite_mul]

/-- The trace bound from finite rows, activation, and the total slot mass.
This is the pairing lower estimate in Section 5. -/
theorem quarter_le_mean_slot_pairing {Ξ : Type*} [Fintype Ξ]
    (rows : I → SlotRow Ξ E) (hactive : ∀ i, (1 / 2 : ℝ) ≤ (rows i).activation)
    (hmass : ∑ i, (rows i).mass = 1)
    (law : FiniteLaw Ω) (sample : Ω → I → ℝ) (hcov : IdentityCovariance law sample) :
    1 / 4 ≤ law.mean (fun t =>
      linearCombination (fun i => (rows i).dual) (sample t)
        (linearCombination (fun i => (rows i).primal) (sample t))) := by
  rw [mean_pairing_eq_trace law sample hcov]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (rows i).quarter_mass_le_pairing (hactive i))
  have he : (∑ i, (rows i).mass / 4) = 1 / 4 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hmass, one_mul]
  rwa [he] at h

end Pairing

/-- Uniform law on a nonempty finite space. -/
noncomputable def FiniteLaw.uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FiniteLaw Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [nsmul_eq_mul, hc]

section FairSigns

variable [DecidableEq I]

noncomputable def fairSign (t : I → Bool) (i : I) : ℝ := if t i then 1 else -1

private def flipCoordinate (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun t j := if j = i then !(t j) else t j
  invFun t j := if j = i then !(t j) else t j
  left_inv t := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv t := by
    funext j
    by_cases h : j = i <;> simp [h]

/-- Direct counting proof for the actual uniform law on Boolean sign
vectors. Off the diagonal, flipping one coordinate is a sign-reversing
bijection of the sample space. -/
theorem fair_sign_covariance :
    IdentityCovariance (FiniteLaw.uniform (I → Bool)) (fairSign (I := I)) := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, show (fun t : I → Bool => fairSign t i * fairSign t i) = fun _ => 1 by
      funext t
      cases h : t i <;> norm_num [fairSign, h]]
    exact FiniteLaw.mean_const _ _
  · rw [ite_eq_right hij]
    have hflip (t : I → Bool) :
        fairSign (flipCoordinate i t) i * fairSign (flipCoordinate i t) j =
          -(fairSign t i * fairSign t j) := by
      cases h : t i <;> cases hj : t j <;>
        norm_num [fairSign, flipCoordinate, h, hj, Ne.symm hij]
    have h := Equiv.sum_comp (flipCoordinate i) (fun t => fairSign t i * fairSign t j)
    simp_rw [hflip, Finset.sum_neg_distrib] at h
    have hz : (∑ t : I → Bool, fairSign t i * fairSign t j) = 0 := by linarith
    simp only [FiniteLaw.mean, FiniteLaw.uniform, ← Finset.mul_sum, hz, mul_zero]

end FairSigns

section Trial

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct the previous checkpoint's scalar trial from the upstream
conditional arrays. The pairing mean is now proved from the slot data.
The test's small second moment remains a separate input here. -/
noncomputable def MomentTrial.ofSlotRows {d : ℕ} (rows : Fin d → SlotRow Ω E)
    {Ξ : Type*} [Fintype Ξ] (law : FiniteLaw Ξ) (sample : Ξ → Fin d → ℝ)
    (hcov : IdentityCovariance law sample)
    (hactive : ∀ i, (1 / 2 : ℝ) ≤ (rows i).activation)
    (hmass : ∑ i, (rows i).mass = 1)
    (D : Seminorm ℝ (Fin d → ℝ)) (A : ℝ)
    (hP : ∀ v, ‖linearCombination (fun i => (rows i).primal) v‖ ≤ A * D v)
    (hQ : ∀ v, ‖linearCombination (fun i => (rows i).dual) v‖ ≤ A * D v)
    (hD : law.mean (fun t => (D (sample t))^2) < 1) : MomentTrial E A where
  dimension := d
  test := D
  primal := linearCombination (fun i => (rows i).primal)
  dual := linearCombination (fun i => (rows i).dual)
  primal_le := hP
  dual_le := hQ
  pairMean := law.mean fun t => linearCombination (fun i => (rows i).dual) (sample t)
    (linearCombination (fun i => (rows i).primal) (sample t))
  testSecond := law.mean (fun t => (D (sample t))^2)
  positive := by
    intro a b hab
    unfold FiniteLaw.mean
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro t _
    simpa only [mul_add, mul_left_comm] using mul_nonneg (law.nonneg t) (hab (sample t))
  pairMean_ge := quarter_le_mean_slot_pairing rows hactive hmass law sample hcov
  testSecond_lt := hD

end Trial

#print axioms mean_pairing_eq_trace
#print axioms quarter_le_mean_slot_pairing
#print axioms fair_sign_covariance
#print axioms MomentTrial.ofSlotRows

end Maurey
