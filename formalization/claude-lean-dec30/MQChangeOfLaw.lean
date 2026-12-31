import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MQResolvent
import MQBalance
import MQEnergy

/-!
# MQChangeOfLaw: the full finite change of law from raw data

The positive solution `g` of the resolvent equation is produced by
`MQResolvent.resolvent` and is not assumed. It is then eliminated:
`MQBalance` gives the telescoping of path masses and detailed balance,
and `MQEnergy` gives the energy estimate.
-/

namespace MQChangeOfLaw

noncomputable section

open Finset

/-- Total edge cost `x i i₁ + x i₁ i₂ + ⋯` along the path `i, l₁, …, l_k`. -/
def pathCost {ι : Type*} (x : ι → ι → ℝ) : ι → List ι → ℝ
  | _, [] => 0
  | i, j :: l => x i j + pathCost x j l

-- Scope: the path penalty with `w = exp(-x)` is the exponential of minus the total
-- edge cost, proved by induction on the list with an arbitrary start.
theorem pen_exp {ι : Type*} [Fintype ι] (x : ι → ι → ℝ) (i : ι) (l : List ι) :
    MQBalance.pen (fun a c => Real.exp (-x a c)) i l = Real.exp (-pathCost x i l) := by
  induction l generalizing i with
  | nil => simp [MQBalance.pen, pathCost]
  | cons j l ih =>
    simp only [MQBalance.pen, pathCost]
    rw [ih j, ← Real.exp_add]
    congr 1
    ring

-- Scope: full finite change of law from raw data. Finite nonempty state space,
-- `π > 0`, `b ≥ 0` with zero diagonal and `π`-reversible, `v > 0`, symmetric costs
-- `x ≥ 0`, `w = exp(-x)`. There exist positive masses `m` and nonnegative rates `q`
-- with zero diagonal and detailed balance such that, for every start and every finite
-- list, the new path mass is the old one times `v(i₀) v(i_k)` times the penalty.
-- The penalty equals `exp(-(sum of edge costs))`, and the energy bound
-- `∑ᵢⱼ mᵢ qᵢⱼ xᵢⱼ ≤ ∑ᵢ mᵢ` holds. No resolvent solution `g` is assumed.
theorem change_of_law {ι : Type*} [Fintype ι] [Nonempty ι]
    (π v : ι → ℝ) (b x : ι → ι → ℝ)
    (hπ : ∀ i, 0 < π i) (hb : ∀ i j, 0 ≤ b i j) (hdiag : ∀ i, b i i = 0)
    (hrev : ∀ i j, π i * b i j = π j * b j i)
    (hv : ∀ i, 0 < v i) (hx : ∀ i j, 0 ≤ x i j) (hxs : ∀ i j, x i j = x j i) :
    ∃ m : ι → ℝ, ∃ q : ι → ι → ℝ,
      (∀ i, 0 < m i) ∧ (∀ i j, 0 ≤ q i j) ∧ (∀ i, q i i = 0) ∧
      (∀ i j, m i * q i j = m j * q j i) ∧
      (∀ (i : ι) (l : List ι), MQBalance.mass m q i l
          = MQBalance.mass π b i l * v i * v (MQBalance.lastState i l)
              * MQBalance.pen (fun a c => Real.exp (-x a c)) i l) ∧
      (∀ (i : ι) (l : List ι),
          MQBalance.pen (fun a c => Real.exp (-x a c)) i l = Real.exp (-pathCost x i l)) ∧
      ∑ i, ∑ j, m i * q i j * x i j ≤ ∑ i, m i := by
  have hw0 : ∀ i j, 0 ≤ Real.exp (-x i j) := fun i j => (Real.exp_pos _).le
  have hw1 : ∀ i j, Real.exp (-x i j) ≤ 1 := fun i j =>
    Real.exp_le_one_iff.mpr (by linarith [hx i j])
  obtain ⟨g, ⟨hgeq, -, hgpos⟩, -⟩ :=
    MQResolvent.resolvent b (fun a c => Real.exp (-x a c)) hb hw0 hw1 v
  have hg : ∀ i, 0 < g i := hgpos hv
  have heq : ∀ i, (1 + ∑ j, b i j) * g i - ∑ j, b i j * Real.exp (-x i j) * g j = v i :=
    hgeq
  refine ⟨MQBalance.newMass π v g, MQBalance.newRate b (fun a c => Real.exp (-x a c)) g v,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold MQBalance.newMass
    exact mul_pos (mul_pos (hπ i) (hv i)) (hg i)
  · intro i j
    unfold MQBalance.newRate
    exact div_nonneg (mul_nonneg (mul_nonneg (hb i j) (Real.exp_pos _).le) (hg j).le)
      (hv i).le
  · intro i
    exact MQBalance.newRate_diag b _ g v hdiag i
  · intro i j
    exact MQBalance.detailed_balance π b _ g v hrev
      (fun a c => by
        show Real.exp (-x a c) = Real.exp (-x c a)
        rw [hxs a c]) hv i j
  · intro i l
    exact MQBalance.mass_new π b _ g v hb hg hv heq i l
  · intro i l
    exact pen_exp x i l
  · have hE := MQEnergy.energy_estimate π g v b x (fun i => (hπ i).le) hb hrev hg hv
      hx hxs heq
    have hL : ∑ i, ∑ j, MQBalance.newMass π v g i
          * MQBalance.newRate b (fun a c => Real.exp (-x a c)) g v i j * x i j
        = ∑ i, ∑ j, π i * b i j * Real.exp (-x i j) * g i * g j * x i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hvi : v i * (v i)⁻¹ = 1 := mul_inv_cancel₀ (hv i).ne'
      show π i * v i * g i * (b i j * Real.exp (-x i j) * g j / v i) * x i j = _
      rw [div_eq_mul_inv]
      linear_combination (π i * g i * b i j * Real.exp (-x i j) * g j * x i j) * hvi
    have hR : ∑ i, MQBalance.newMass π v g i = ∑ i, π i * g i * v i :=
      Finset.sum_congr rfl (fun i _ => by unfold MQBalance.newMass; ring)
    rw [hL, hR]
    exact hE

end

end MQChangeOfLaw

#print axioms MQChangeOfLaw.pen_exp
#print axioms MQChangeOfLaw.change_of_law
