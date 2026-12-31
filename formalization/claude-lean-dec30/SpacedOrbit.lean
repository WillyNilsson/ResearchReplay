import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SpacedOrbit: the algebraic averaging step

Setting: a finite abelian group `G` (written multiplicatively), a subgroup `T`,
and rational functions `b δ : G → ℚ`.

The correlation of `b` against the translate of `δ` by `h` is `∑ j, b j * δ (h * j)`.

The span hypothesis says that the `δ`-translates span the rational space of
functions with zero sum on every `T`-coset. It is stated concretely: every
elementary difference `e_x - e_y`, with `x, y` in the same `T`-coset, is a
rational combination `∑ k, c k * δ (k * ·)` of translates. Since `G` is finite,
this is exactly membership in the span.

In the manuscript this span statement is derived from the irreducibility of the
cyclotomic polynomial. That derivation is NOT formalized here. The span is an
explicit hypothesis.
-/

namespace SpacedOrbit

open Finset

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
  (T : Subgroup G) [DecidablePred (· ∈ T)]

theorem card_pos : 0 < (univ.filter (· ∈ T)).card :=
  Finset.card_pos.mpr ⟨1, by simp⟩

/-- Averaging a correlation over `T` kills it when `δ` has zero coset sums. -/
theorem avg_corr_zero {δ : G → ℚ}
    (hδ : ∀ x, ∑ t ∈ univ.filter (· ∈ T), δ (x * t) = 0) (b : G → ℚ) (h : G) :
    ∑ t ∈ univ.filter (· ∈ T), ∑ j, b j * δ (h * t * j) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum]
  have : ∑ t ∈ univ.filter (· ∈ T), δ (h * t * j)
      = ∑ t ∈ univ.filter (· ∈ T), δ (h * j * t) :=
    Finset.sum_congr rfl (fun t _ => by rw [mul_right_comm])
  rw [this, hδ, mul_zero]

/-- Converse direction: if `δ` has zero sum on every `T`-coset and `b` is constant
on `T`-cosets, then all correlations vanish. -/
theorem corr_zero_of_const {b δ : G → ℚ}
    (hδ : ∀ x, ∑ t ∈ univ.filter (· ∈ T), δ (x * t) = 0)
    (hb : ∀ x y, x⁻¹ * y ∈ T → b x = b y) (h : G) :
    ∑ j, b j * δ (h * j) = 0 := by
  have key : ∀ t ∈ univ.filter (· ∈ T),
      ∑ j, b j * δ (h * j) = ∑ j, b j * δ (h * t * j) := by
    intro t ht
    have htT : t ∈ T := (Finset.mem_filter.mp ht).2
    have hre : ∑ j, b j * δ (h * j) = ∑ j, b (t * j) * δ (h * (t * j)) :=
      (Fintype.sum_equiv (Equiv.mulLeft t)
        (fun j => b (t * j) * δ (h * (t * j))) (fun j => b j * δ (h * j))
        (fun j => rfl)).symm
    rw [hre]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : j⁻¹ * (t * j) = t := by rw [mul_comm t j, inv_mul_cancel_left]
    have h2 : b j = b (t * j) := hb j (t * j) (by rw [h1]; exact htT)
    rw [← h2, mul_assoc h t j]
  have hsum : ∑ t ∈ univ.filter (· ∈ T), (∑ j, b j * δ (h * j)) = 0 := by
    rw [Finset.sum_congr rfl key]
    exact avg_corr_zero T hδ b h
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rcases mul_eq_zero.mp hsum with hc | hc
  · exact absurd hc (Nat.cast_ne_zero.mpr (card_pos T).ne')
  · exact hc

/-- Forward direction: if all correlations vanish and the elementary coset
differences lie in the span of the `δ`-translates, then `b` is constant on
`T`-cosets. -/
theorem const_of_corr_zero {b δ : G → ℚ}
    (hspan : ∀ x y, x⁻¹ * y ∈ T → ∃ c : G → ℚ, ∀ j,
      ((if j = x then (1 : ℚ) else 0) - (if j = y then 1 else 0))
        = ∑ k, c k * δ (k * j))
    (hcorr : ∀ h, ∑ j, b j * δ (h * j) = 0) :
    ∀ x y, x⁻¹ * y ∈ T → b x = b y := by
  intro x y hxy
  obtain ⟨c, hc⟩ := hspan x y hxy
  have e1 : ∑ j, b j * ((if j = x then (1 : ℚ) else 0) - (if j = y then 1 else 0))
      = b x - b y := by
    simp [mul_sub, Finset.sum_sub_distrib]
  have e2 : ∑ j, b j * ((if j = x then (1 : ℚ) else 0) - (if j = y then 1 else 0))
      = 0 := by
    calc ∑ j, b j * ((if j = x then (1 : ℚ) else 0) - (if j = y then 1 else 0))
        = ∑ j, b j * ∑ k, c k * δ (k * j) :=
          Finset.sum_congr rfl (fun j _ => by rw [hc j])
      _ = ∑ j, ∑ k, b j * (c k * δ (k * j)) :=
          Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
      _ = ∑ k, ∑ j, b j * (c k * δ (k * j)) := Finset.sum_comm
      _ = ∑ k, c k * ∑ j, b j * δ (k * j) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = 0 := by simp [hcorr]
  linarith

/-- Scope: orthogonality of `b` to all `δ`-translates is equivalent to `b` being
constant on `T`-cosets. This assumes the span hypothesis, which is used for the
forward direction, and zero coset sums of `δ`, which is used for the converse. -/
theorem corr_zero_iff_const {b δ : G → ℚ}
    (hspan : ∀ x y, x⁻¹ * y ∈ T → ∃ c : G → ℚ, ∀ j,
      ((if j = x then (1 : ℚ) else 0) - (if j = y then 1 else 0))
        = ∑ k, c k * δ (k * j))
    (hδ : ∀ x, ∑ t ∈ univ.filter (· ∈ T), δ (x * t) = 0) :
    (∀ h, ∑ j, b j * δ (h * j) = 0) ↔ (∀ x y, x⁻¹ * y ∈ T → b x = b y) :=
  ⟨fun hc => const_of_corr_zero T hspan hc,
   fun hb h => corr_zero_of_const T hδ hb h⟩

/-- Scope: separation of levels by averaging over `T`. Suppose a `T`-invariant
lower-level summand `a` plus the correlation of `b` against `δ`-translates
vanishes identically, and `δ` has zero `T`-coset sums. Then `a = 0` and every
correlation vanishes. -/
theorem separation (a b δ : G → ℚ) (ha : ∀ h t, t ∈ T → a (h * t) = a h)
    (hδ : ∀ x, ∑ t ∈ univ.filter (· ∈ T), δ (x * t) = 0)
    (heq : ∀ h, a h + ∑ j, b j * δ (h * j) = 0) :
    (∀ h, a h = 0) ∧ (∀ h, ∑ j, b j * δ (h * j) = 0) := by
  have hA : ∀ h, a h = 0 := by
    intro h
    have hs : ∑ t ∈ univ.filter (· ∈ T),
        (a (h * t) + ∑ j, b j * δ (h * t * j)) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      exact heq (h * t)
    rw [Finset.sum_add_distrib, avg_corr_zero T hδ b h, add_zero] at hs
    rw [Finset.sum_congr rfl (fun t ht => ha h t (Finset.mem_filter.mp ht).2),
      Finset.sum_const, nsmul_eq_mul] at hs
    rcases mul_eq_zero.mp hs with hc | hc
    · exact absurd hc (Nat.cast_ne_zero.mpr (card_pos T).ne')
    · exact hc
  refine ⟨hA, fun h => ?_⟩
  have := heq h
  rw [hA h, zero_add] at this
  exact this

/-- Scope: the full averaging step. The span and zero-sum hypotheses are as above,
and `a` is a `T`-invariant lower-level summand. If the combined equation holds,
then `a = 0` and `b` is constant on every `T`-coset. -/
theorem averaging_step (a b δ : G → ℚ) (ha : ∀ h t, t ∈ T → a (h * t) = a h)
    (hspan : ∀ x y, x⁻¹ * y ∈ T → ∃ c : G → ℚ, ∀ j,
      ((if j = x then (1 : ℚ) else 0) - (if j = y then 1 else 0))
        = ∑ k, c k * δ (k * j))
    (hδ : ∀ x, ∑ t ∈ univ.filter (· ∈ T), δ (x * t) = 0)
    (heq : ∀ h, a h + ∑ j, b j * δ (h * j) = 0) :
    (∀ h, a h = 0) ∧ (∀ x y, x⁻¹ * y ∈ T → b x = b y) := by
  obtain ⟨hA, hC⟩ := separation T a b δ ha hδ heq
  exact ⟨hA, const_of_corr_zero T hspan hC⟩

end SpacedOrbit

#print axioms SpacedOrbit.corr_zero_iff_const
#print axioms SpacedOrbit.separation
#print axioms SpacedOrbit.averaging_step
