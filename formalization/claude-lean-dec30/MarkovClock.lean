import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Energy as a clock (Section "Estimates for the induction step")

Finite state space `ι`. Data:
* masses `m i ≥ 0` with `0 < ∑ m`,
* jump rates `q i j ≥ 0` and killing rates `k i ≥ 0`,
* nonnegative edge costs `w i j ≥ 0` (standing for `w(g_{ij})`).

We set `a(i) = ∑_j q_ij w_ij`, `λ_i = a(i) + 1/∑_j m_j`, new masses `m_i λ_i`,
new rates `q_ij / λ_i` and `k_i / λ_i`. Starting masses are data that the
construction does not touch, so they are unchanged by definition.
-/

namespace MarkovClock

open Finset

variable {ι : Type*} [Fintype ι]

/-- `a(i) = ∑_j q_ij w(g_ij)`. -/
noncomputable def rateCost (q w : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, q i j * w i j

/-- The clock factor `λ_i = a(i) + 1 / ∑_j m_j`. -/
noncomputable def clock (m : ι → ℝ) (q w : ι → ι → ℝ) (i : ι) : ℝ :=
  rateCost q w i + 1 / ∑ j, m j

noncomputable def newMass (m : ι → ℝ) (q w : ι → ι → ℝ) (i : ι) : ℝ :=
  m i * clock m q w i

noncomputable def newRate (m : ι → ℝ) (q w : ι → ι → ℝ) (i j : ι) : ℝ :=
  q i j / clock m q w i

noncomputable def newKill (m k : ι → ℝ) (q w : ι → ι → ℝ) (i : ι) : ℝ :=
  k i / clock m q w i

/-- `D = ∑_e c_e w(g_e)` with oriented edge masses `c_{ij} = m_i q_ij`. -/
noncomputable def energy (m : ι → ℝ) (q w : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, m i * q i j * w i j

lemma sum_div' (f : ι → ℝ) (c : ℝ) : (∑ i, f i) / c = ∑ i, f i / c := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (div_eq_mul_inv _ _).symm

lemma rateCost_nonneg (q w : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (hw : ∀ i j, 0 ≤ w i j) (i : ι) : 0 ≤ rateCost q w i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hq i j) (hw i j)

lemma clock_pos (m : ι → ℝ) (q w : ι → ι → ℝ) (hM : 0 < ∑ j, m j)
    (hq : ∀ i j, 0 ≤ q i j) (hw : ∀ i j, 0 ≤ w i j) (i : ι) :
    0 < clock m q w i := by
  unfold clock
  have h1 := rateCost_nonneg q w hq hw i
  have h2 : 0 < 1 / ∑ j, m j := one_div_pos.mpr hM
  linarith

lemma div_div_same (x y c : ℝ) (h : c ≠ 0) : x / c / (y / c) = x / y := by
  calc x / c / (y / c) = x * y⁻¹ * (c * c⁻¹) := by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    _ = x / y := by rw [mul_inv_cancel₀ h, mul_one, div_eq_mul_inv]

/-- Scope: complete mass and normalization properties of the new clock
`λ_i = a(i) + 1/M`, `M = ∑ m`: preservation of oriented edge weights `m_i q_ij`,
killing masses `m_i k_i`, the energy `D`, jump and killing probabilities of the
embedded jump chain, the bound `a'(i) ≤ 1`, and total new mass `D + 1`
(hence `≤ 2` when `D ≤ 1`). -/
theorem clock_properties (m k : ι → ℝ) (q w : ι → ι → ℝ)
    (hM : 0 < ∑ j, m j) (hq : ∀ i j, 0 ≤ q i j) (hw : ∀ i j, 0 ≤ w i j) :
    (∀ i j, newMass m q w i * newRate m q w i j = m i * q i j) ∧
    (∀ i, newMass m q w i * newKill m k q w i = m i * k i) ∧
    energy (newMass m q w) (newRate m q w) w = energy m q w ∧
    (∀ i j, newRate m q w i j / ((∑ l, newRate m q w i l) + newKill m k q w i)
        = q i j / ((∑ l, q i l) + k i)) ∧
    (∀ i, newKill m k q w i / ((∑ l, newRate m q w i l) + newKill m k q w i)
        = k i / ((∑ l, q i l) + k i)) ∧
    (∀ i, rateCost (newRate m q w) w i ≤ 1) ∧
    (∑ i, newMass m q w i = energy m q w + 1) ∧
    (energy m q w ≤ 1 → ∑ i, newMass m q w i ≤ 2) := by
  have hc := clock_pos m q w hM hq hw
  -- edge weights
  have hedge : ∀ i j, newMass m q w i * newRate m q w i j = m i * q i j := by
    intro i j
    have h := (hc i).ne'
    unfold newMass newRate
    calc m i * clock m q w i * (q i j / clock m q w i)
        = m i * q i j * (clock m q w i * (clock m q w i)⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = m i * q i j := by rw [mul_inv_cancel₀ h, mul_one]
  have hkill : ∀ i, newMass m q w i * newKill m k q w i = m i * k i := by
    intro i
    have h := (hc i).ne'
    unfold newMass newKill
    calc m i * clock m q w i * (k i / clock m q w i)
        = m i * k i * (clock m q w i * (clock m q w i)⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = m i * k i := by rw [mul_inv_cancel₀ h, mul_one]
  have hden : ∀ i, (∑ l, newRate m q w i l) + newKill m k q w i
      = ((∑ l, q i l) + k i) / clock m q w i := by
    intro i
    unfold newRate newKill
    rw [add_div, sum_div']
  have hM2 : ∑ i, newMass m q w i = energy m q w + 1 := by
    have h1 : ∑ i, m i * rateCost q w i = energy m q w := by
      unfold rateCost energy
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, m i * (1 / ∑ j, m j) = 1 := by
      rw [← Finset.sum_mul, mul_one_div_cancel hM.ne']
    unfold newMass clock
    calc ∑ i, m i * (rateCost q w i + 1 / ∑ j, m j)
        = ∑ i, (m i * rateCost q w i + m i * (1 / ∑ j, m j)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = energy m q w + 1 := by rw [Finset.sum_add_distrib, h1, h2]
  refine ⟨hedge, hkill, ?_, ?_, ?_, ?_, hM2, ?_⟩
  · unfold energy
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hedge i j]
  · intro i j
    rw [hden i]
    unfold newRate
    exact div_div_same _ _ _ (hc i).ne'
  · intro i
    rw [hden i]
    unfold newKill
    exact div_div_same _ _ _ (hc i).ne'
  · intro i
    have hs : rateCost (newRate m q w) w i = rateCost q w i / clock m q w i := by
      unfold rateCost newRate
      rw [sum_div']
      exact Finset.sum_congr rfl fun j _ => by rw [div_mul_eq_mul_div]
    rw [hs, div_le_one (hc i)]
    unfold clock
    have h2 : 0 < 1 / ∑ j, m j := one_div_pos.mpr hM
    linarith
  · intro hD
    rw [hM2]
    linarith

end MarkovClock

#print axioms MarkovClock.clock_properties
