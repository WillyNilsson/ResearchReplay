module

public import Nilsson.GoldSample
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Choosing both the paired position and the auxiliary k-set

The witness and its colors are fixed first. A uniformly chosen paired
position must have zero inertia, then a k-set is sampled away from that
position and reweighted by eq:toweromega. We prove bounds independent
of the window size and of the choice of witness.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld.Sample
open Finset

variable {I C : Type*} [DecidableEq I] [DecidableEq C] [Fintype C]
  {s z : Finset I} {f : I → C} {r k n : ℕ}

/-- A frequency of at least 1/r in the original window for each of the
zero-inertia labels. We also impose explicit size thresholds. -/
structure Frequent (s z : Finset I) (f : I → C) (r k n : ℕ) : Prop where
  subset : z ⊆ s
  lower : ∀ b, s.card ≤ r * count f b z
  density : s.card ≤ r * z.card
  many : 2*r ≤ s.card
  room : 2*k < z.card
  scale : 4*r*n ≤ k
  variance : 2 * Fintype.card C * k ≤ n^2
  k_pos : 2 ≤ k
  n_pos : 0 < n

theorem Frequent.after_erase (h : Frequent s z f r k n) (a : I) (b : C) :
    2*n*(z.erase a).card ≤ k * count f b (z.erase a) := by
  have he : count f b z ≤ count f b (z.erase a) + 1 := by
    unfold count
    rw [filter_erase]
    have he := pred_card_le_card_erase (s := z.filter (fun i => f i = b)) (a := a)
    omega
  have half : s.card ≤ 2*r * count f b (z.erase a) := by
    have h' := (h.lower b).trans (Nat.mul_le_mul_left r he)
    rw [Nat.mul_add, Nat.mul_one] at h'
    have hm := h.many
    rw [Nat.mul_assoc]
    omega
  calc
    _ ≤ 2*n * s.card := Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _ |>.trans h.subset))
    _ ≤ 2*n * (2*r * count f b (z.erase a)) := Nat.mul_le_mul_left _ half
    _ = 4*r*n * count f b (z.erase a) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h.scale

theorem Frequent.enough (h : Frequent s z f r k n) (a : I) :
    k ≤ (z.erase a).card := by
  have he := pred_card_le_card_erase (s := z) (a := a)
  have hm := h.room
  omega

theorem Frequent.weight_bound (h : Frequent s z f r k n) (a : I) (J : Finset I) :
    weight k (s.erase a) (z.erase a) J ≤ ((2*r : ℕ) : ℝ)^k := by
  apply weight_le (h.enough a)
  refine (card_le_card (erase_subset _ _)).trans (h.density.trans ?_)
  rw [mul_comm 2, mul_assoc]
  apply Nat.mul_le_mul_left
  have he := pred_card_le_card_erase (s := z) (a := a)
  have hm := h.room
  omega

/-- Average weight of successes after designation of the pairing prime. -/
def after (s z : Finset I) (f : I → C) (k n : ℕ) (a : I) : ℝ :=
  ∑ J ∈ (s.erase a).powersetCard k,
    ((s.erase a).card.choose k : ℝ)⁻¹ * weight k (s.erase a) (z.erase a) J *
    (if balanced f n J then 1 else 0)

theorem Frequent.after_bounds (h : Frequent s z f r k n) (a : I) :
    1/2 ≤ after s z f k n a ∧ after s z f k n a ≤ 1 := by
  have ht := erase_subset_erase a h.subset
  refine ⟨weighted_half f ht h.k_pos (h.enough a) h.n_pos (h.after_erase a) h.variance, ?_⟩
  have he := weight_average ht k
  rw [ite_eq_left (h.enough a)] at he
  refine le_trans ?_ he.le
  apply sum_le_sum
  intro J _
  split
  · rw [mul_one]
  · rw [mul_zero]
    exact mul_nonneg (by positivity) (weight_nonneg ..)


/-- Weighted one-draw success mass. The outer uniform choice of a
contributes only if a belongs to the zero set. -/
def initialMass (s z : Finset I) (f : I → C) (k n : ℕ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s, if a ∈ z then after s z f k n a else 0

/-- Uniform in the window and both sample sizes. -/
theorem Frequent.initial_bounds (h : Frequent s z f r k n) :
    1/(2*(r : ℝ)) ≤ initialMass s z f k n ∧ initialMass s z f k n ≤ 1 := by
  have he : s.filter (· ∈ z) = z := by
    ext a
    exact mem_filter.trans ⟨fun h => h.2, fun ha => ⟨h.subset ha,ha⟩⟩
  have hs : 0 < (s.card : ℝ) := by
    exact_mod_cast (show 0 < s.card by
      have := h.room
      have := card_le_card h.subset
      omega)
  have hr : 0 < (r : ℝ) := by
    have hz : (s.card : ℝ) ≤ r * (z.card : ℝ) := by exact_mod_cast h.density
    by_contra! h'
    exact hs.not_ge (hz.trans (mul_nonpos_of_nonpos_of_nonneg h' (by positivity)))
  have hlo : (z.card : ℝ) * (1/2) ≤ ∑ a ∈ z, after s z f k n a := by
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := z) (fun a _ => (h.after_bounds a).1)
  have hhi : (∑ a ∈ z, after s z f k n a) ≤ (z.card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := z) (fun a _ => (h.after_bounds a).2)
  rw [initialMass, ← sum_filter, he, inv_mul_eq_div]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hs, one_mul]
    calc
      _ ≤ (r : ℝ) * z.card := by exact_mod_cast h.density
      _ = (z.card : ℝ) * (1/2) * (2*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by positivity)
  · rw [div_le_iff₀ hs, one_mul]
    exact hhi.trans (by exact_mod_cast card_le_card h.subset)


/-- Population of successful witnesses before either designation. There is
no restriction on the mass of its complement. -/
structure Pool (A I C : Type*) [DecidableEq I] [DecidableEq C] [Fintype C]
    (r k n : ℕ) where
  μ : A → ℝ
  nonneg : ∀ a, 0 ≤ μ a
  slots : A → Finset I
  zeros : A → Finset I
  color : A → I → C
  frequent : ∀ a, Frequent (slots a) (zeros a) (color a) r k n

namespace Pool
variable {A : Type*} [Fintype A] (T : Pool A I C r k n)

def total := ∑ a, T.μ a

def success := ∑ a, T.μ a * initialMass (T.slots a) (T.zeros a) (T.color a) k n

theorem bounds : T.total / (2*r) ≤ T.success ∧ T.success ≤ T.total := by
  constructor
  · rw [div_eq_mul_inv, total, sum_mul]
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (T.nonneg a)
    simpa only [one_div] using ((T.frequent a).initial_bounds).1
  · apply sum_le_sum
    intro a _
    exact (mul_le_mul_of_nonneg_left ((T.frequent a).initial_bounds).2 (T.nonneg a)).trans_eq
      (mul_one _)

end Pool

end Nilsson.Goldfeld.Sample
end

