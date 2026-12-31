import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# MQFiniteTail

Finite layer-cake absorption argument (no integration).

* `tail_comparison`: if for every threshold `u > 0` the `m`-mass of `{A ≥ u}` is at most
  the `w`-mass of `{B ≥ u}`, then `∑ m A^p ≤ ∑ w B^p` for every `p > 0`.
  The weights are arbitrary reals; nonnegativity is not even needed.
  Proof: induction on the number of distinct positive values, subtracting the smallest
  positive threshold (generalised to any monotone `φ` with `φ 0 = 0`).
* `layer_cake_absorption`: the absorption step of the manuscript.
* `clock_survival`: `(n/(n+1))^n ≥ exp(-1)` for `n ≥ 1`.
-/

namespace MQFiniteTail

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The finite set of positive values taken by `A` or by `B`. -/
noncomputable def posVals (A : ι → ℝ) (B : κ → ℝ) : Finset ℝ :=
  (Finset.univ.image A ∪ Finset.univ.image B).filter (fun x => 0 < x)

lemma mem_posVals {A : ι → ℝ} {B : κ → ℝ} {x : ℝ} :
    x ∈ posVals A B ↔ ((∃ i, A i = x) ∨ (∃ j, B j = x)) ∧ 0 < x := by
  simp only [posVals, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]

lemma zero_of_posVals_empty {A : ι → ℝ} {B : κ → ℝ} (hA : ∀ i, 0 ≤ A i)
    (hB : ∀ j, 0 ≤ B j) (h : posVals A B = ∅) : (∀ i, A i = 0) ∧ (∀ j, B j = 0) := by
  constructor
  · intro i
    by_contra hne
    have hpos : 0 < A i := lt_of_le_of_ne (hA i) (Ne.symm hne)
    have hm : A i ∈ posVals A B := mem_posVals.2 ⟨Or.inl ⟨i, rfl⟩, hpos⟩
    rw [h] at hm
    simp at hm
  · intro j
    by_contra hne
    have hpos : 0 < B j := lt_of_le_of_ne (hB j) (Ne.symm hne)
    have hm : B j ∈ posVals A B := mem_posVals.2 ⟨Or.inr ⟨j, rfl⟩, hpos⟩
    rw [h] at hm
    simp at hm

lemma both_sums_zero (m : ι → ℝ) (w : κ → ℝ) {A : ι → ℝ} {B : κ → ℝ} (φ : ℝ → ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j) (hφ0 : φ 0 = 0) (h : posVals A B = ∅) :
    ∑ i, m i * φ (A i) ≤ ∑ j, w j * φ (B j) := by
  obtain ⟨hA0, hB0⟩ := zero_of_posVals_empty hA hB h
  have h1 : ∑ i, m i * φ (A i) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [hA0 i, hφ0, mul_zero])
  have h2 : ∑ j, w j * φ (B j) = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [hB0 j, hφ0, mul_zero])
  linarith

/-- Splitting off the smallest positive threshold `a`. -/
lemma split_sum (m : ι → ℝ) (A : ι → ℝ) (φ : ℝ → ℝ) (a : ℝ)
    (ha : 0 < a) (hA : ∀ i, 0 ≤ A i) (hφ0 : φ 0 = 0) (hmin : ∀ i, 0 < A i → a ≤ A i) :
    ∑ i, m i * φ (A i) =
      (∑ i ∈ univ.filter (fun i => a ≤ A i), m i) * φ a +
        ∑ i, m i * (φ (max (A i - a) 0 + a) - φ a) := by
  rw [Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases (hA i).lt_or_eq with h | h
  · have hle := hmin i h
    have hmx : max (A i - a) 0 = A i - a := max_eq_left (by linarith)
    rw [if_pos hle, hmx, sub_add_cancel]
    ring
  · have hn : ¬ a ≤ A i := not_le.2 (by rw [← h]; exact ha)
    have hmx : max (A i - a) 0 = 0 := max_eq_right (by rw [← h]; linarith)
    rw [if_neg hn, hmx, zero_add, ← h, hφ0]
    ring

theorem tail_comparison_aux (m : ι → ℝ) (w : κ → ℝ) :
    ∀ (n : ℕ) (A : ι → ℝ) (B : κ → ℝ) (φ : ℝ → ℝ),
      (∀ i, 0 ≤ A i) → (∀ j, 0 ≤ B j) → φ 0 = 0 → MonotoneOn φ (Set.Ici 0) →
      (posVals A B).card ≤ n →
      (∀ u : ℝ, 0 < u →
        ∑ i ∈ univ.filter (fun i => u ≤ A i), m i ≤
          ∑ j ∈ univ.filter (fun j => u ≤ B j), w j) →
      ∑ i, m i * φ (A i) ≤ ∑ j, w j * φ (B j) := by
  intro n
  induction n with
  | zero =>
    intro A B φ hA hB hφ0 _ hn _
    exact both_sums_zero m w φ hA hB hφ0 (Finset.card_eq_zero.1 (Nat.le_zero.1 hn))
  | succ n ih =>
    intro A B φ hA hB hφ0 hφ hn htail
    by_cases hE : posVals A B = ∅
    · exact both_sums_zero m w φ hA hB hφ0 hE
    · have hne : (posVals A B).Nonempty := Finset.nonempty_iff_ne_empty.2 hE
      obtain ⟨a, ha_mem, ha_le⟩ : ∃ a ∈ posVals A B, ∀ x ∈ posVals A B, a ≤ x :=
        ⟨(posVals A B).min' hne, Finset.min'_mem _ hne, fun x hx => Finset.min'_le _ x hx⟩
      have ha_pos : 0 < a := (mem_posVals.1 ha_mem).2
      have hminA : ∀ i, 0 < A i → a ≤ A i :=
        fun i h => ha_le _ (mem_posVals.2 ⟨Or.inl ⟨i, rfl⟩, h⟩)
      have hminB : ∀ j, 0 < B j → a ≤ B j :=
        fun j h => ha_le _ (mem_posVals.2 ⟨Or.inr ⟨j, rfl⟩, h⟩)
      rw [split_sum m A φ a ha_pos hA hφ0 hminA, split_sum w B φ a ha_pos hB hφ0 hminB]
      have hφa : 0 ≤ φ a := by
        have h0a := @hφ 0 (Set.mem_Ici.2 le_rfl) a (Set.mem_Ici.2 ha_pos.le) ha_pos.le
        rwa [hφ0] at h0a
      have h1 := mul_le_mul_of_nonneg_right (htail a ha_pos) hφa
      have hψ0 : (fun x => φ (x + a) - φ a) 0 = 0 := by
        show φ (0 + a) - φ a = 0
        rw [zero_add, sub_self]
      have hψ : MonotoneOn (fun x => φ (x + a) - φ a) (Set.Ici 0) := by
        intro x hx y hy hxy
        have hx' : (0:ℝ) ≤ x := hx
        have hy' : (0:ℝ) ≤ y := hy
        have hh := hφ (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ x + a))
          (Set.mem_Ici.2 (by linarith : (0:ℝ) ≤ y + a)) (by linarith : x + a ≤ y + a)
        show φ (x + a) - φ a ≤ φ (y + a) - φ a
        linarith
      have hcard : (posVals (fun i => max (A i - a) 0) (fun j => max (B j - a) 0)).card
          ≤ n := by
        have hsub : posVals (fun i => max (A i - a) 0) (fun j => max (B j - a) 0) ⊆
            ((posVals A B).erase a).image (fun x => x - a) := by
          intro x hx
          rcases mem_posVals.1 hx with ⟨⟨i, hi⟩ | ⟨j, hj⟩, hxpos⟩
          · have hi' : max (A i - a) 0 = x := hi
            have hgt : 0 < A i - a := by
              by_contra hc
              have hc' : A i - a ≤ 0 := not_lt.1 hc
              have h00 : max (A i - a) 0 = 0 := max_eq_right hc'
              linarith
            have hx_eq : x = A i - a := by rw [← hi', max_eq_left hgt.le]
            exact Finset.mem_image.2 ⟨A i, Finset.mem_erase.2
              ⟨fun h => by linarith, mem_posVals.2 ⟨Or.inl ⟨i, rfl⟩, by linarith⟩⟩,
              hx_eq.symm⟩
          · have hj' : max (B j - a) 0 = x := hj
            have hgt : 0 < B j - a := by
              by_contra hc
              have hc' : B j - a ≤ 0 := not_lt.1 hc
              have h00 : max (B j - a) 0 = 0 := max_eq_right hc'
              linarith
            have hx_eq : x = B j - a := by rw [← hj', max_eq_left hgt.le]
            exact Finset.mem_image.2 ⟨B j, Finset.mem_erase.2
              ⟨fun h => by linarith, mem_posVals.2 ⟨Or.inr ⟨j, rfl⟩, by linarith⟩⟩,
              hx_eq.symm⟩
        calc _ ≤ (((posVals A B).erase a).image (fun x => x - a)).card :=
              Finset.card_le_card hsub
          _ ≤ ((posVals A B).erase a).card := Finset.card_image_le
          _ = (posVals A B).card - 1 := Finset.card_erase_of_mem ha_mem
          _ ≤ n := by omega
      have htail' : ∀ u : ℝ, 0 < u →
          ∑ i ∈ univ.filter (fun i => u ≤ max (A i - a) 0), m i ≤
            ∑ j ∈ univ.filter (fun j => u ≤ max (B j - a) 0), w j := by
        intro u hu
        have key : ∀ y : ℝ, u ≤ max (y - a) 0 ↔ u + a ≤ y := by
          intro y
          constructor
          · intro h
            rcases le_max_iff.1 h with h' | h'
            · linarith
            · linarith
          · intro h
            exact le_max_of_le_left (by linarith)
        have eA : univ.filter (fun i => u ≤ max (A i - a) 0) =
            univ.filter (fun i => u + a ≤ A i) :=
          Finset.filter_congr (fun i _ => key (A i))
        have eB : univ.filter (fun j => u ≤ max (B j - a) 0) =
            univ.filter (fun j => u + a ≤ B j) :=
          Finset.filter_congr (fun j _ => key (B j))
        rw [eA, eB]
        exact htail (u + a) (by linarith)
      have h2 : ∑ i, m i * (φ (max (A i - a) 0 + a) - φ a) ≤
          ∑ j, w j * (φ (max (B j - a) 0 + a) - φ a) :=
        ih (fun i => max (A i - a) 0) (fun j => max (B j - a) 0)
          (fun x => φ (x + a) - φ a) (fun i => le_max_right _ _) (fun j => le_max_right _ _)
          hψ0 hψ hcard htail'
      linarith

-- Scope: reusable finite tail comparison (finite layer-cake principle), for arbitrary
-- real weights (in particular arbitrary nonnegative ones) and any exponent p > 0.
theorem tail_comparison (m : ι → ℝ) (w : κ → ℝ) (A : ι → ℝ) (B : κ → ℝ) (p : ℝ)
    (hp : 0 < p) (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    (htail : ∀ u : ℝ, 0 < u →
      ∑ i ∈ univ.filter (fun i => u ≤ A i), m i ≤
        ∑ j ∈ univ.filter (fun j => u ≤ B j), w j) :
    ∑ i, m i * A i ^ p ≤ ∑ j, w j * B j ^ p := by
  have h0 : (fun x : ℝ => x ^ p) 0 = 0 := Real.zero_rpow (ne_of_gt hp)
  have hmono : MonotoneOn (fun x : ℝ => x ^ p) (Set.Ici 0) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow hx hxy hp.le
  exact tail_comparison_aux m w _ A B (fun x => x ^ p) hA hB h0 hmono le_rfl htail

-- Scope: the finite layer-cake absorption step: from the tail inequality
-- mass{D ≥ u} ≤ mass{32K V ≥ u} + c·mass{8D ≥ u} for all u > 0, and c·8^p ≤ 1/2,
-- conclude ∑ m D^p ≤ 2 (32K)^p ∑ m V^p.
theorem layer_cake_absorption (m D V : ι → ℝ) (p K c : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hD : ∀ i, 0 ≤ D i) (hV : ∀ i, 0 ≤ V i)
    (hp : 1 ≤ p) (hK : 1 ≤ K) (hc : 0 ≤ c) (hc8 : c * (8:ℝ) ^ p ≤ 1 / 2)
    (htail : ∀ u : ℝ, 0 < u →
      ∑ i ∈ univ.filter (fun i => u ≤ D i), m i ≤
        ∑ i ∈ univ.filter (fun i => u ≤ 32 * K * V i), m i
          + c * ∑ i ∈ univ.filter (fun i => u ≤ 8 * D i), m i) :
    ∑ i, m i * D i ^ p ≤ 2 * (32 * K) ^ p * ∑ i, m i * V i ^ p := by
  have hsplit : ∀ u : ℝ,
      ∑ j ∈ univ.filter (fun j => u ≤ Sum.elim (fun i => 32 * K * V i) (fun i => 8 * D i) j),
          Sum.elim m (fun i => c * m i) j =
        ∑ i ∈ univ.filter (fun i => u ≤ 32 * K * V i), m i
          + c * ∑ i ∈ univ.filter (fun i => u ≤ 8 * D i), m i := by
    intro u
    simp only [Finset.sum_filter, Fintype.sum_sum_type, Finset.mul_sum, Sum.elim_inl,
      Sum.elim_inr, mul_ite, mul_zero]
    congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> rfl)
  have hBnn : ∀ j, 0 ≤ Sum.elim (fun i => 32 * K * V i) (fun i => 8 * D i) j := by
    intro j
    rcases j with i | i
    · show 0 ≤ 32 * K * V i
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (hV i)
    · show 0 ≤ 8 * D i
      exact mul_nonneg (by norm_num) (hD i)
  have hcmp := tail_comparison m (Sum.elim m (fun i => c * m i)) D
    (Sum.elim (fun i => 32 * K * V i) (fun i => 8 * D i)) p (by linarith) hD hBnn
    (fun u hu => (htail u hu).trans_eq (hsplit u).symm)
  rw [Fintype.sum_sum_type] at hcmp
  have hcmp' : ∑ i, m i * D i ^ p ≤
      ∑ i, m i * (32 * K * V i) ^ p + ∑ i, c * m i * (8 * D i) ^ p := hcmp
  have e1 : ∑ i, m i * (32 * K * V i) ^ p = (32 * K) ^ p * ∑ i, m i * V i ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.mul_rpow (by linarith : (0:ℝ) ≤ 32 * K) (hV i)]
    ring
  have e2 : ∑ i, c * m i * (8 * D i) ^ p = c * (8:ℝ) ^ p * ∑ i, m i * D i ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (hD i)]
    ring
  have hS : 0 ≤ ∑ i, m i * D i ^ p :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hm i) (Real.rpow_nonneg (hD i) p))
  have habs : c * (8:ℝ) ^ p * ∑ i, m i * D i ^ p ≤ 1 / 2 * ∑ i, m i * D i ^ p :=
    mul_le_mul_of_nonneg_right hc8 hS
  rw [e1, e2] at hcmp'
  linarith

lemma npow_mono_aux {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_mul (npow_mono_aux ha hab n) hab ha (pow_nonneg (le_trans ha hab) n)

-- Scope: geometric clock survival estimate (n/(n+1))^n ≥ exp(-1) for n ≥ 1.
theorem clock_survival (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-1) ≤ ((n:ℝ) / (n + 1)) ^ n := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hne : (n:ℝ) ≠ 0 := ne_of_gt hnpos
  have hne1 : (n:ℝ) + 1 ≠ 0 := by linarith
  have hinv : 0 ≤ 1 / (n:ℝ) := div_nonneg zero_le_one hnpos.le
  have h1 : 1 + 1 / (n:ℝ) ≤ Real.exp (1 / (n:ℝ)) := by
    have := Real.add_one_le_exp (1 / (n:ℝ))
    linarith
  have h2 : (1 + 1 / (n:ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n:ℝ)) ^ n ≤ Real.exp (1 / (n:ℝ)) ^ n :=
          npow_mono_aux (by linarith) h1 n
      _ = Real.exp ((n:ℝ) * (1 / (n:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hne]
  have e : (n:ℝ) / (n + 1) * (1 + 1 / n) = 1 := by
    rw [div_mul_eq_mul_div, mul_add, mul_one, mul_one_div_cancel hne, div_self hne1]
  have h3 : ((n:ℝ) / (n + 1)) ^ n * (1 + 1 / (n:ℝ)) ^ n = 1 := by
    rw [← mul_pow, e, one_pow]
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have hE' : Real.exp 1 ≠ 0 := ne_of_gt hE
  have hq : 0 ≤ ((n:ℝ) / (n + 1)) ^ n := pow_nonneg (div_nonneg hnpos.le (by linarith)) n
  have h4 : 1 ≤ Real.exp 1 * ((n:ℝ) / (n + 1)) ^ n := by
    calc (1:ℝ) = ((n:ℝ) / (n + 1)) ^ n * (1 + 1 / (n:ℝ)) ^ n := h3.symm
      _ ≤ ((n:ℝ) / (n + 1)) ^ n * Real.exp 1 := mul_le_mul_of_nonneg_left h2 hq
      _ = Real.exp 1 * ((n:ℝ) / (n + 1)) ^ n := mul_comm _ _
  rw [Real.exp_neg]
  calc (Real.exp 1)⁻¹ = (Real.exp 1)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Real.exp 1)⁻¹ * (Real.exp 1 * ((n:ℝ) / (n + 1)) ^ n) :=
        mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hE.le)
    _ = ((n:ℝ) / (n + 1)) ^ n := inv_mul_cancel_left₀ hE' _

end MQFiniteTail

#print axioms MQFiniteTail.tail_comparison
#print axioms MQFiniteTail.layer_cake_absorption
#print axioms MQFiniteTail.clock_survival
