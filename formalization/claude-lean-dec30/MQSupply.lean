import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQSupply: the supply-to-demand contraction

For nonnegative `a : Fin m → ℝ` (supply) and `b : Fin n → ℝ` (demand) with
`∑ b² ≤ ∑ a²`, the matrix `K = b aᵀ / ‖a‖²` has the following properties.

* It is entrywise nonnegative.
* It maps `a` to `b`.
* It is a contraction: `∑ (K x)² ≤ ∑ x²`.

Vanishing supply (`∑ a² = 0`) is covered as follows. Lean's convention
`x / 0 = 0` makes `K = 0`, and then necessarily `b = 0`. Empty arrays
(`m = 0` or `n = 0`) are covered since all statements are over arbitrary
`m n : ℕ`. Finally `K (c • a) = c • b` for every scalar `c`.
-/

namespace MQSupply

open Finset

/-- The matrix `b aᵀ / ‖a‖²`, with rows indexed by demand and columns by supply. -/
noncomputable def K {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) : Fin n → Fin m → ℝ :=
  fun i j => b i * a j / ∑ k, a k ^ 2

lemma K_nonneg {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ i, 0 ≤ b i) (i : Fin n) (j : Fin m) :
    0 ≤ K a b i j :=
  div_nonneg (mul_nonneg (hb i) (ha j)) (sum_nonneg (fun k _ => sq_nonneg (a k)))

lemma apply_eq {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) (i : Fin n) :
    ∑ j, K a b i j * x j = b i * (∑ j, a j * x j) / ∑ k, a k ^ 2 := by
  show ∑ j, b i * a j / (∑ k, a k ^ 2) * x j = _
  simp only [div_eq_mul_inv]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- Vanishing supply forces vanishing demand. -/
lemma demand_zero_of_supply_zero {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (h : ∑ i, b i ^ 2 ≤ ∑ j, a j ^ 2) (hS : ∑ j, a j ^ 2 = 0) (i : Fin n) : b i = 0 := by
  have hb0 : ∑ i, b i ^ 2 = 0 :=
    le_antisymm (h.trans hS.le) (sum_nonneg (fun k _ => sq_nonneg (b k)))
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (b k))).1 hb0 i
    (Finset.mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

/-- With vanishing supply, the constructed matrix is the zero matrix. -/
lemma K_zero_of_supply_zero {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (hS : ∑ j, a j ^ 2 = 0) (i : Fin n) (j : Fin m) : K a b i j = 0 := by
  show b i * a j / ∑ k, a k ^ 2 = 0
  rw [hS, div_zero]

lemma K_maps {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (h : ∑ i, b i ^ 2 ≤ ∑ j, a j ^ 2) (i : Fin n) :
    ∑ j, K a b i j * a j = b i := by
  rw [apply_eq]
  by_cases hS : ∑ j, a j ^ 2 = 0
  · rw [hS, div_zero, demand_zero_of_supply_zero a b h hS i]
  · have hsum : ∑ j, a j * a j = ∑ j, a j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => (sq (a j)).symm)
    rw [hsum, mul_div_assoc, div_self hS, mul_one]

lemma K_contract {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (h : ∑ i, b i ^ 2 ≤ ∑ j, a j ^ 2) (x : Fin m → ℝ) :
    ∑ i, (∑ j, K a b i j * x j) ^ 2 ≤ ∑ j, x j ^ 2 := by
  simp only [apply_eq]
  have hX : 0 ≤ ∑ j, x j ^ 2 := sum_nonneg (fun k _ => sq_nonneg (x k))
  by_cases hS : ∑ j, a j ^ 2 = 0
  · have hz : ∀ i, (b i * (∑ j, a j * x j) / ∑ k, a k ^ 2) ^ 2 = 0 := by
      intro i
      rw [hS, div_zero]
      ring
    rw [Finset.sum_eq_zero (fun i _ => hz i)]
    exact hX
  · have hSpos : 0 < ∑ j, a j ^ 2 :=
      lt_of_le_of_ne (sum_nonneg (fun k _ => sq_nonneg (a k))) (Ne.symm hS)
    have hP : (∑ j, a j * x j) ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, x j ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h2 : (∑ j, a j ^ 2) * ((∑ j, a j ^ 2) * ((∑ j, a j * x j) / ∑ k, a k ^ 2) ^ 2)
        ≤ (∑ j, a j ^ 2) * ∑ j, x j ^ 2 := by
      calc (∑ j, a j ^ 2) * ((∑ j, a j ^ 2) * ((∑ j, a j * x j) / ∑ k, a k ^ 2) ^ 2)
          = ((∑ j, a j * x j) / (∑ k, a k ^ 2) * ∑ k, a k ^ 2) ^ 2 := by ring
        _ = (∑ j, a j * x j) ^ 2 := by rw [div_mul_cancel₀ _ hS]
        _ ≤ _ := hP
    have h3 := le_of_mul_le_mul_left h2 hSpos
    calc ∑ i, (b i * (∑ j, a j * x j) / ∑ k, a k ^ 2) ^ 2
        = (∑ i, b i ^ 2) * ((∑ j, a j * x j) / ∑ k, a k ^ 2) ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
      _ ≤ (∑ j, a j ^ 2) * ((∑ j, a j * x j) / ∑ k, a k ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ ≤ ∑ j, x j ^ 2 := h3

lemma K_scalar {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (h : ∑ i, b i ^ 2 ≤ ∑ j, a j ^ 2) (c : ℝ) (i : Fin n) :
    ∑ j, K a b i j * (c * a j) = c * b i := by
  calc ∑ j, K a b i j * (c * a j) = ∑ j, c * (K a b i j * a j) :=
        Finset.sum_congr rfl (fun j _ => by ring)
    _ = c * ∑ j, K a b i j * a j := (Finset.mul_sum _ _ _).symm
    _ = c * b i := by rw [K_maps a b h i]

/- Scope: the supply-to-demand contraction for finite real arrays of
arbitrary (possibly zero) lengths. It includes vanishing supply, where `K = 0`
and then `b = 0`. It also includes the coefficient identity `K (c a) = c b`. -/
theorem supply_demand_contraction {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ i, 0 ≤ b i)
    (h : ∑ i, b i ^ 2 ≤ ∑ j, a j ^ 2) :
    ∃ K : Fin n → Fin m → ℝ,
      (∀ i j, 0 ≤ K i j) ∧
      (∀ i, ∑ j, K i j * a j = b i) ∧
      (∀ x : Fin m → ℝ, ∑ i, (∑ j, K i j * x j) ^ 2 ≤ ∑ j, x j ^ 2) ∧
      (∀ (c : ℝ) i, ∑ j, K i j * (c * a j) = c * b i) ∧
      (∑ j, a j ^ 2 = 0 → ∀ i j, K i j = 0) :=
  ⟨K a b, K_nonneg a b ha hb, K_maps a b h, K_contract a b h, K_scalar a b h,
    fun hS => K_zero_of_supply_zero a b hS⟩

end MQSupply

#print axioms MQSupply.supply_demand_contraction
