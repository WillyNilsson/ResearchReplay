import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite, discrete formalization of the excursion argument
(quantile.tex, Section "An excursion at fixed probability", and sharp.tex constants).

Modelling choices (no continuous time is modelled):
* `R i j` plays the role of `P_i(Y_T = j)`; reversibility is the finite detailed
  balance `π i * R i j = π j * R j i` with `π` positive.
* `μ` is a submass with `∑_i μ_i R(i,j) ≤ π_j` (the strong Markov / lack of memory
  input is taken as this hypothesis), and `h = μ / π`.
* For each start `i`, a finite probability space `(Ω, p i)`; `A i` is the indicator
  (valued in `[0,1]`) of `d(i, Y_T) ≥ r`; `c i ≥ 0` is the occupation cost
  `∫_0^T h(Y_s) ds`, whose expectation is assumed bounded by `(Rh)_i`
  (the equality of density and survival function of `T` is an external input).
* The probability of avoiding the extra leaf jumps is `exp(-δ * cost)`; the upper
  test (q:test) applied to the leaf-augmented chain is taken as the hypothesis
  `htest` on the retained leaf mass.
* The triangle-inequality splitting of `P_π(Δ ≥ 4r)` is the hypothesis `hsplit`,
  and the bound on the first event is `hfirst`.
-/

namespace MQOccupation

open Finset

/-- Occupation bound `(R h)_i ≤ 1` from finite detailed balance and `μ R ≤ π`. -/
theorem occupation_bound {ι : Type*} [Fintype ι] (π : ι → ℝ) (R : ι → ι → ℝ) (μ : ι → ℝ)
    (hπ : ∀ i, 0 < π i) (hdb : ∀ i j, π i * R i j = π j * R j i)
    (hsub : ∀ j, ∑ i, μ i * R i j ≤ π j) (i : ι) :
    ∑ j, R i j * (μ j / π j) ≤ 1 := by
  have key : ∀ j, R i j * (μ j / π j) = (μ j * R j i) / π i := by
    intro j
    have h1 := hπ i
    have h2' : π j ≠ 0 := ne_of_gt (hπ j)
    rw [eq_div_iff (ne_of_gt h1)]
    calc R i j * (μ j / π j) * π i = (μ j / π j) * (π i * R i j) := by ring
      _ = (μ j / π j) * (π j * R j i) := by rw [hdb i j]
      _ = μ j * R j i * (π j * (π j)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = μ j * R j i := by rw [mul_inv_cancel₀ h2', mul_one]
  have key' : ∀ j, R i j * (μ j / π j) = (μ j * R j i) * (π i)⁻¹ := by
    intro j
    rw [key j, div_eq_mul_inv]
  rw [Finset.sum_congr rfl (fun j _ => key' j), ← Finset.sum_mul, ← div_eq_mul_inv]
  rw [div_le_one (hπ i)]
  exact hsub i

/-- Pointwise-in-start lower bound: `E[A e^{-δ c}] ≥ P(A) - δ` when `E[c] ≤ 1`. -/
theorem leaf_mean_lower {Ω : Type*} [Fintype Ω] (p A c : Ω → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hp : ∀ ω, 0 ≤ p ω) (hA0 : ∀ ω, 0 ≤ A ω) (hA1 : ∀ ω, A ω ≤ 1)
    (hc : ∀ ω, 0 ≤ c ω) (hEc : ∑ ω, p ω * c ω ≤ 1) :
    ∑ ω, p ω * A ω - δ ≤ ∑ ω, p ω * (A ω * Real.exp (-(δ * c ω))) := by
  have hpt : ∀ ω, p ω * A ω - δ * (p ω * c ω)
      ≤ p ω * (A ω * Real.exp (-(δ * c ω))) := by
    intro ω
    have he : 1 - δ * c ω ≤ Real.exp (-(δ * c ω)) := by
      have := Real.add_one_le_exp (-(δ * c ω)); linarith
    have hdc : 0 ≤ δ * c ω := mul_nonneg hδ (hc ω)
    have h1 : A ω * (1 - δ * c ω) ≤ A ω * Real.exp (-(δ * c ω)) :=
      mul_le_mul_of_nonneg_left he (hA0 ω)
    have h2 : A ω - δ * c ω ≤ A ω * (1 - δ * c ω) := by
      nlinarith [mul_nonneg (sub_nonneg.2 (hA1 ω)) hdc]
    have h3 := mul_le_mul_of_nonneg_left (le_trans h2 h1) (hp ω)
    have h4 : p ω * (A ω - δ * c ω) = p ω * A ω - δ * (p ω * c ω) := by ring
    linarith
  have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ (Finset.univ : Finset Ω)) => hpt ω)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have hd : δ * ∑ ω, p ω * c ω ≤ δ * 1 := mul_le_mul_of_nonneg_left hEc hδ
  linarith

/-- Scope: the leaf argument, giving
`P ≤ η + 2(1+δ)η/δ + δ` (equation (q:maj), first inequality), under the
finite stochastic hypotheses described in the module docstring. -/
theorem excursion_bound {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (π : ι → ℝ) (R : ι → ι → ℝ) (μ : ι → ℝ)
    (p A c : ι → Ω → ℝ) (δ η P first : ℝ)
    (hπ : ∀ i, 0 < π i) (hdb : ∀ i j, π i * R i j = π j * R j i)
    (hsub : ∀ j, ∑ i, μ i * R i j ≤ π j)
    (hμ0 : ∀ i, 0 ≤ μ i) (hmass : ∑ i, μ i ≤ 1)
    (hp : ∀ i ω, 0 ≤ p i ω) (_hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hA0 : ∀ i ω, 0 ≤ A i ω) (hA1 : ∀ i ω, A i ω ≤ 1)
    (hc : ∀ i ω, 0 ≤ c i ω)
    (hEc : ∀ i, ∑ ω, p i ω * c i ω ≤ ∑ j, R i j * (μ j / π j))
    (hδ : 0 < δ)
    (htest : (δ / 2) * ∑ i, μ i * ∑ ω, p i ω * (A i ω * Real.exp (-(δ * c i ω)))
      ≤ (1 + δ) * η)
    (hsplit : P ≤ first + ∑ i, μ i * ∑ ω, p i ω * A i ω)
    (hfirst : first ≤ η) :
    P ≤ η + 2 * (1 + δ) * η / δ + δ := by
  have hocc := occupation_bound π R μ hπ hdb hsub
  have hE : ∀ i, ∑ ω, p i ω * c i ω ≤ 1 := fun i => le_trans (hEc i) (hocc i)
  have hlow : ∀ i, ∑ ω, p i ω * A i ω - δ
      ≤ ∑ ω, p i ω * (A i ω * Real.exp (-(δ * c i ω))) := fun i =>
    leaf_mean_lower (p i) (A i) (c i) δ hδ.le (hp i) (hA0 i) (hA1 i) (hc i) (hE i)
  have hsum : ∑ i, μ i * (∑ ω, p i ω * A i ω - δ)
      ≤ ∑ i, μ i * ∑ ω, p i ω * (A i ω * Real.exp (-(δ * c i ω))) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlow i) (hμ0 i)
  have hexp : ∑ i, μ i * (∑ ω, p i ω * A i ω - δ)
      = ∑ i, μ i * ∑ ω, p i ω * A i ω - δ * ∑ i, μ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hL : ∑ i, μ i * ∑ ω, p i ω * (A i ω * Real.exp (-(δ * c i ω)))
      ≤ 2 * (1 + δ) * η / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith [htest]
  have hM : δ * ∑ i, μ i ≤ δ * 1 := mul_le_mul_of_nonneg_left hmass hδ.le
  rw [hexp] at hsum
  linarith

/-- Scope: constants of sharp.tex at `δ = 1/64`, `η = δ²/16`:
`η + 2(1+δ)η/δ + δ ≤ 2δ`, hence `P_π(Δ ≥ 4r) ≤ 2δ` under the same hypotheses. -/
theorem excursion_bound_const {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (π : ι → ℝ) (R : ι → ι → ℝ) (μ : ι → ℝ)
    (p A c : ι → Ω → ℝ) (δ η P first : ℝ)
    (hδdef : δ = 1 / 64) (hηdef : η = δ ^ 2 / 16)
    (hπ : ∀ i, 0 < π i) (hdb : ∀ i j, π i * R i j = π j * R j i)
    (hsub : ∀ j, ∑ i, μ i * R i j ≤ π j)
    (hμ0 : ∀ i, 0 ≤ μ i) (hmass : ∑ i, μ i ≤ 1)
    (hp : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hA0 : ∀ i ω, 0 ≤ A i ω) (hA1 : ∀ i ω, A i ω ≤ 1)
    (hc : ∀ i ω, 0 ≤ c i ω)
    (hEc : ∀ i, ∑ ω, p i ω * c i ω ≤ ∑ j, R i j * (μ j / π j))
    (htest : (δ / 2) * ∑ i, μ i * ∑ ω, p i ω * (A i ω * Real.exp (-(δ * c i ω)))
      ≤ (1 + δ) * η)
    (hsplit : P ≤ first + ∑ i, μ i * ∑ ω, p i ω * A i ω)
    (hfirst : first ≤ η) :
    P ≤ 2 * δ := by
  have hδ : 0 < δ := by rw [hδdef]; norm_num
  have h := excursion_bound π R μ p A c δ η P first hπ hdb hsub hμ0 hmass hp hp1
    hA0 hA1 hc hEc hδ htest hsplit hfirst
  have hnum : η + 2 * (1 + δ) * η / δ + δ ≤ 2 * δ := by
    rw [hηdef, hδdef]; norm_num
  linarith

end MQOccupation

#print axioms MQOccupation.occupation_bound
#print axioms MQOccupation.excursion_bound
#print axioms MQOccupation.excursion_bound_const
