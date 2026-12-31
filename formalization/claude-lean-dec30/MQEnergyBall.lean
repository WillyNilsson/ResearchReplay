import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# MQEnergyBall

Two resolvent-type bounds from the proof of Lemma `energy` (ball.tex),
formulated for finite real arrays.

Setting: a finite vertex type `V`, a finite edge type `E`, and endpoint maps
`e₁ e₂ : E → V`. Each edge is counted once. Weights `a b : E → ℝ` are given,
together with a vertex measure `μ : V → ℝ`.

The `a`-degree of a vertex `i` is
`deg_a(i) = ∑_{e : e₁ e = i} a e + ∑_{e : e₂ e = i} a e`.
-/

namespace MQEnergyBall

open Finset

/-- Reindexing a sum over edges as a sum over vertices weighted by degrees. -/
lemma edge_sum_eq {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (f : V → ℝ) (g : E → V) (a : E → ℝ) :
    ∑ e, a e * f (g e) = ∑ i, f i * ∑ e, (if g e = i then a e else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hh : ∀ i, f i * (if g e = i then a e else 0) = if g e = i then f i * a e else 0 :=
    fun i => by split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => hh i), Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  ring

/-- Scope: first key bound. Suppose `μ ≥ 0` and the energy order `E_a ≤ E_b`
holds on all functions. Let `λ > 0` and let `u` solve the resolvent equation
in weak form
`∑ μᵢ hᵢ zᵢ = ∑ μᵢ uᵢ zᵢ + λ ∑ b_e (du)_e (dz)_e` for all `z`.
Then `4 λ ∑ a_e (du)_e² ≤ ∑ μᵢ hᵢ²`.
The proof tests with `z = u` and expands `∑ μ (h - 2u)² ≥ 0`. -/
theorem resolvent_energy_bound {V E : Type*} [Fintype V] [Fintype E]
    (e₁ e₂ : E → V) (a b : E → ℝ) (μ h u : V → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (hμ : ∀ i, 0 ≤ μ i)
    (hab : ∀ z : V → ℝ, ∑ e, a e * (z (e₁ e) - z (e₂ e)) ^ 2
        ≤ ∑ e, b e * (z (e₁ e) - z (e₂ e)) ^ 2)
    (hweak : ∀ z : V → ℝ, ∑ i, μ i * h i * z i
        = ∑ i, μ i * u i * z i
          + lam * ∑ e, b e * (u (e₁ e) - u (e₂ e)) * (z (e₁ e) - z (e₂ e))) :
    4 * lam * ∑ e, a e * (u (e₁ e) - u (e₂ e)) ^ 2 ≤ ∑ i, μ i * h i ^ 2 := by
  have hw := hweak u
  have hb : ∑ e, b e * (u (e₁ e) - u (e₂ e)) * (u (e₁ e) - u (e₂ e))
      = ∑ e, b e * (u (e₁ e) - u (e₂ e)) ^ 2 :=
    Finset.sum_congr rfl (fun e _ => by ring)
  rw [hb] at hw
  have hpos : 0 ≤ ∑ i, μ i * (h i - 2 * u i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hμ i) (sq_nonneg _))
  have hexp : ∑ i, μ i * (h i - 2 * u i) ^ 2
      = ∑ i, μ i * h i ^ 2 - 4 * ∑ i, μ i * h i * u i + 4 * ∑ i, μ i * u i * u i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have ha := hab u
  have h4 : 4 * lam * ∑ e, a e * (u (e₁ e) - u (e₂ e)) ^ 2
      ≤ 4 * lam * ∑ e, b e * (u (e₁ e) - u (e₂ e)) ^ 2 :=
    mul_le_mul_of_nonneg_left ha (by linarith)
  linarith

/-- Scope: second key bound. Assume `a ≥ 0` and degree domination
`deg_a(i) ≤ 4 μᵢ` for every vertex `i`. Then for an arbitrary `h`,
`∑_e a_e (|h(e₁ e)| + |h(e₂ e)|)² ≤ 8 ∑ μᵢ hᵢ²`. -/
theorem abs_difference_bound {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (e₁ e₂ : E → V) (a : E → ℝ) (μ : V → ℝ)
    (ha : ∀ e, 0 ≤ a e)
    (hdeg : ∀ i, (∑ e, if e₁ e = i then a e else 0)
        + (∑ e, if e₂ e = i then a e else 0) ≤ 4 * μ i)
    (h : V → ℝ) :
    ∑ e, a e * (|h (e₁ e)| + |h (e₂ e)|) ^ 2 ≤ 8 * ∑ i, μ i * h i ^ 2 := by
  have k1 : ∑ e, a e * h (e₁ e) ^ 2
      = ∑ i, h i ^ 2 * ∑ e, (if e₁ e = i then a e else 0) :=
    edge_sum_eq (fun i => h i ^ 2) e₁ a
  have k2 : ∑ e, a e * h (e₂ e) ^ 2
      = ∑ i, h i ^ 2 * ∑ e, (if e₂ e = i then a e else 0) :=
    edge_sum_eq (fun i => h i ^ 2) e₂ a
  have step1 : ∑ e, a e * (|h (e₁ e)| + |h (e₂ e)|) ^ 2
      ≤ ∑ e, (2 * (a e * h (e₁ e) ^ 2) + 2 * (a e * h (e₂ e) ^ 2)) := by
    apply Finset.sum_le_sum
    intro e _
    have h1 : (|h (e₁ e)| + |h (e₂ e)|) ^ 2 ≤ 2 * h (e₁ e) ^ 2 + 2 * h (e₂ e) ^ 2 := by
      nlinarith [sq_abs (h (e₁ e)), sq_abs (h (e₂ e)), sq_nonneg (|h (e₁ e)| - |h (e₂ e)|)]
    have h2 := mul_le_mul_of_nonneg_left h1 (ha e)
    linarith
  have step2 : ∑ e, (2 * (a e * h (e₁ e) ^ 2) + 2 * (a e * h (e₂ e) ^ 2))
      = 2 * ∑ e, a e * h (e₁ e) ^ 2 + 2 * ∑ e, a e * h (e₂ e) ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have step3 : ∑ i, h i ^ 2 * ∑ e, (if e₁ e = i then a e else 0)
      + ∑ i, h i ^ 2 * ∑ e, (if e₂ e = i then a e else 0)
      ≤ 4 * ∑ i, μ i * h i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h3 := mul_le_mul_of_nonneg_left (hdeg i) (sq_nonneg (h i))
    linarith
  linarith

end MQEnergyBall

#print axioms MQEnergyBall.resolvent_energy_bound
#print axioms MQEnergyBall.abs_difference_bound
