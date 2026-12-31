module

public import Nilsson.GoldCollision
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sampling a k-set without replacement in the tower argument

A direct second moment via counts of subsets containing a specified
singleton or pair. All sampling bounds are finite and uniform over the
underlying set, the colors and the selected witness.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld.Sample
open Finset

variable {I : Type*} [DecidableEq I] {s : Finset I} {k n : ℕ}

private def entry (g : I → ℝ) (i : I) (J : Finset I) : ℝ :=
  if i ∈ J then g i else 0

private theorem outer (g : I → ℝ) (hk : 2 ≤ k) {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    (∑ J ∈ s.powersetCard k, entry g i J * entry g j J) =
      (((s.card - 2).choose (k - 2) : ℝ) * g i * g j) +
      (if j = i then (((s.card - 1).choose (k - 1) : ℝ) -
        (s.card - 2).choose (k - 2)) * (g i)^2 else 0) := by
  have he (J : Finset I) : entry g i J * entry g j J =
      if ({i,j} : Finset I) ⊆ J then g i * g j else 0 := by
    by_cases h : i ∈ J <;> by_cases h' : j ∈ J <;> simp [entry, insert_subset_iff, singleton_subset_iff, h, h']
  have hs : ({i,j} : Finset I) ⊆ s := by simp [insert_subset_iff, singleton_subset_iff, hi,hj]
  have hb : ({i,j} : Finset I).card ≤ k := by
    refine le_trans ?_ hk
    simpa using card_insert_le i ({j} : Finset I)
  simp_rw [he]
  rw [← sum_filter, sum_const, card_filter_powersetCard_subset _ _ _ hs hb, nsmul_eq_mul]
  by_cases h : j = i
  · subst j
    simp
    ring
  · simp only [card_pair (Ne.symm h), ite_eq_right h, add_zero, mul_assoc]

/-- Exact centered second moment, summed over all k-sets. The dependence
between distinct membership events contributes the second binomial. -/
theorem centered_second_moment (g : I → ℝ) (hk : 2 ≤ k)
    (hg : ∑ i ∈ s, g i = 0) :
    (∑ J ∈ s.powersetCard k, (∑ i ∈ J, g i)^2) =
      (((s.card - 1).choose (k - 1) : ℝ) - (s.card - 2).choose (k - 2)) *
        ∑ i ∈ s, (g i)^2 := by
  have row (J : Finset I) (h : J ∈ s.powersetCard k) :
      ∑ i ∈ J, g i = ∑ i ∈ s, entry g i J := by
    have e : s.filter (· ∈ J) = J := by
      ext i
      exact mem_filter.trans ⟨fun h => h.2, fun hi => ⟨(mem_powersetCard.mp h).1 hi, hi⟩⟩
    simp only [entry, ← sum_filter, e]
  have expand (J : Finset I) (h : J ∈ s.powersetCard k) :
      (∑ i ∈ J, g i)^2 = ∑ i ∈ s, ∑ j ∈ s, entry g i J * entry g j J := by
    rw [row J h, pow_two, sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  rw [sum_congr rfl expand, sum_comm, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm, sum_congr rfl (fun j hj => outer g hk hi hj), sum_add_distrib,
    ← mul_sum, hg, mul_zero, zero_add]
  simp [hi]

private theorem incidence {m : ℕ} (hm : k ≤ m) (hk : 2 ≤ k) :
    ((m-1).choose (k-1) : ℝ) * m = (m.choose k : ℝ) * k := by
  cases m with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ k =>
      rw [mul_comm]
      exact_mod_cast Nat.add_one_mul_choose_eq m k

/-- Uniform variance bound for bounded centered summands. -/
theorem centered_le (g : I → ℝ) (hk : 2 ≤ k) (hm : k ≤ s.card)
    (hg : ∑ i ∈ s, g i = 0) (hb : ∀ i ∈ s, (g i)^2 ≤ 1) :
    (∑ J ∈ s.powersetCard k, (∑ i ∈ J, g i)^2) ≤ (s.card.choose k : ℝ) * k := by
  rw [centered_second_moment g hk hg, ← incidence hm hk]
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _)) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_le_sum hb


variable {C : Type*} [DecidableEq C] (f : I → C)

def count (b : C) (J : Finset I) : ℕ := (J.filter (fun i => f i = b)).card
def short (b : C) (s : Finset I) (k n : ℕ) :=
  (s.powersetCard k).filter (fun J => count f b J < n)

/-- An exact denominator-cleared Chebyshev bound for an individual
color occurring in at least a 2n/k fraction of the window. -/
theorem short_bound {b : C} (hk : 2 ≤ k) (hm : k ≤ s.card)
    (hc : 2*n*s.card ≤ k * count f b s) :
    (short f b s k n).card * n^2 ≤ s.card.choose k * k := by
  let p : ℝ := (count f b s : ℝ) / s.card
  let g : I → ℝ := fun i => (if f i = b then 1 else 0) - p
  have hs : 0 < (s.card : ℝ) := by exact_mod_cast (show 0 < s.card by omega)
  have hp : (s.card : ℝ) * p = count f b s := by unfold p; field_simp
  have h0 : 0 ≤ p := by unfold p; positivity
  have h1 : p ≤ 1 := by
    refine (div_le_iff₀ hs).mpr ?_
    rw [one_mul]
    exact_mod_cast card_filter_le s (fun i => f i = b)
  have he (J : Finset I) : (∑ i ∈ J, g i) = (count f b J : ℝ) - J.card * p := by
    simp only [g, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, count]
  have hg : (∑ i ∈ s, g i) = 0 := by rw [he, hp, sub_self]
  have hb (i : I) (_ : i ∈ s) : (g i)^2 ≤ 1 := by
    unfold g
    split <;> nlinarith
  have hk' : (2 : ℝ)*n ≤ k*p := by
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [mul_assoc (k : ℝ), mul_comm p, hp]
    exact_mod_cast hc
  have hlow (J : Finset I) (hJ : J ∈ short f b s k n) :
      (n : ℝ)^2 ≤ (∑ i ∈ J, g i)^2 := by
    obtain ⟨h,hh⟩ := mem_filter.mp hJ
    have hl : (count f b J : ℝ) < n := by exact_mod_cast hh
    rw [he, (mem_powersetCard.mp h).2, ← neg_sq ((count f b J : ℝ) - (k : ℝ) * p)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have bound : (∑ _J ∈ short f b s k n, (n : ℝ)^2) ≤ (s.card.choose k : ℝ) * k :=
    (sum_le_sum hlow).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans (centered_le g hk hm hg hb))
  rw [sum_const, nsmul_eq_mul] at bound
  exact_mod_cast bound


variable [Fintype C]

def balanced (n : ℕ) (J : Finset I) : Prop := ∀ b, n ≤ count f b J

instance balancedDecidable (n : ℕ) (J : Finset I) : Decidable (balanced f n J) := by
  unfold balanced
  infer_instance

/-- At least half the k-sets are balanced once every color occurs on a
fraction 2n/k or more, and n² ≥ 2·|C|·k. -/
theorem balanced_half (hk : 2 ≤ k) (hm : k ≤ s.card) (hn : 0 < n)
    (hc : ∀ b, 2*n*s.card ≤ k * count f b s)
    (ht : 2 * Fintype.card C * k ≤ n^2) :
    s.card.choose k ≤ 2*((s.powersetCard k).filter (balanced f n)).card := by
  let bad := (s.powersetCard k).filter (fun J => ¬balanced f n J)
  have incl : bad ⊆ univ.biUnion (fun b => short f b s k n) := by
    intro J h
    obtain ⟨hJ,hn⟩ := mem_filter.mp h
    unfold balanced at hn
    push Not at hn
    obtain ⟨b,hb⟩ := hn
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨hJ,hb⟩⟩
  have hb : bad.card * n^2 ≤ Fintype.card C * (s.card.choose k * k) := by
    refine le_trans (Nat.mul_le_mul_right _ ((card_le_card incl).trans card_biUnion_le)) ?_
    rw [sum_mul]
    simpa [sum_const] using (sum_le_sum
      (s := (univ : Finset C)) (fun b _ => short_bound f hk hm (hc b)))
  have hb' : 2*bad.card ≤ s.card.choose k := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 2)
    calc
      _ = 2*(bad.card * n^2) := mul_assoc _ _ _
      _ ≤ 2*(Fintype.card C * (s.card.choose k * k)) := Nat.mul_le_mul_left _ hb
      _ = s.card.choose k * (2 * Fintype.card C * k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have ht' : ((s.powersetCard k).filter (balanced f n)).card + bad.card = s.card.choose k := by
    rw [← card_powersetCard]
    exact card_filter_add_card_filter_not _
  omega


/-- Reweighting transfers every statistic to uniform sampling in z. -/
theorem reweight {z : Finset I} (hz : z ⊆ s) (hm : k ≤ z.card) (g : Finset I → ℝ) :
    (∑ J ∈ s.powersetCard k,
      (s.card.choose k : ℝ)⁻¹ * weight k s z J * g J) =
      (z.card.choose k : ℝ)⁻¹ * ∑ J ∈ z.powersetCard k, g J := by
  have he : (s.powersetCard k).filter (· ⊆ z) = z.powersetCard k := by
    ext J
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hz, h.2⟩, h.1⟩⟩
  have h₁ : (s.card.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hm.trans (card_le_card hz))).ne'
  rw [← he, mul_sum, sum_filter]
  apply sum_congr rfl
  intro J _
  unfold weight
  split
  · rw [div_eq_mul_inv, inv_mul_cancel_left₀ h₁]
  · rw [mul_zero, zero_mul]

/-- Successful weighted one-draw mass from lower bounds on color frequencies.
This supplies the k-independent constant 1/2 in Lemma towerstep. -/
theorem weighted_half {z : Finset I} (hz : z ⊆ s) (hk : 2 ≤ k) (hm : k ≤ z.card)
    (hn : 0 < n) (hc : ∀ b, 2*n*z.card ≤ k * count f b z)
    (ht : 2 * Fintype.card C * k ≤ n^2) :
    (1/2 : ℝ) ≤ ∑ J ∈ s.powersetCard k,
      (s.card.choose k : ℝ)⁻¹ * weight k s z J * (if balanced f n J then 1 else 0) := by
  rw [reweight hz hm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hpos : 0 < (z.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hm
  rw [inv_mul_eq_div, div_le_div_iff₀ (by norm_num) hpos, one_mul, mul_comm _ (2 : ℝ)]
  exact_mod_cast balanced_half f hk hm hn hc ht

/-- An explicit uniform bound on the success weight. The parameter r may
be fixed as the window grows if the zero density stays bounded below. -/
theorem weight_le {z : Finset I} {r : ℕ} (hm : k ≤ z.card)
    (hr : s.card ≤ r * (z.card+1-k)) (J : Finset I) :
    weight k s z J ≤ (r : ℝ)^k := by
  unfold weight
  split
  · have hd : 0 < (z.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hm
    rw [div_le_iff₀ hd]
    suffices h : s.card.choose k ≤ r^k * z.card.choose k by exact_mod_cast h
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
    rw [mul_left_comm k.factorial, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow s.card k).trans
      ((Nat.pow_le_pow_left hr k).trans
        (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)))
  · positivity

end Nilsson.Goldfeld.Sample
end

