import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# WallTie

Tie analysis for the interval criterion (intervals.tex, "The interval criterion").
All quantities are rational. Phases `α i`, slopes `n i`, indexed by `Fin m`
with `m ≥ 3`; no term with zero slope has an integral phase; slopes sum to zero.
`D(q) = ∑ fract(α i + n i * q) - 1`.
-/

namespace WallTie

open Finset

/-- The row function `D(q) = ∑ᵢ fract(αᵢ + nᵢ q) - 1`. -/
def D {m : ℕ} (α n : Fin m → ℚ) (q : ℚ) : ℚ :=
  ∑ i, Int.fract (α i + n i * q) - 1

/-- Number of positive slopes. -/
def posCount {m : ℕ} (n : Fin m → ℚ) : ℕ :=
  (Finset.univ.filter (fun i => 0 < n i)).card

/-- Number of negative slopes. -/
def negCount {m : ℕ} (n : Fin m → ℚ) : ℕ :=
  (Finset.univ.filter (fun i => n i < 0)).card

lemma fract_int_shift (x y : ℚ) (hx : Int.fract x = 0) :
    Int.fract (x + y) = Int.fract y := by
  have hx' : x = (⌊x⌋ : ℚ) := by
    unfold Int.fract at hx
    linarith
  have hf : ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · linarith [Int.floor_le y]
    · linarith [Int.lt_floor_add_one y]
  unfold Int.fract
  rw [hf]
  push_cast
  linarith

lemma step (x a t : ℚ) (hx : Int.fract x = 0) (ha : a ≠ 0) (ht : 0 < t)
    (hs : |a| * t < 1) :
    Int.fract (x + a * t) = a * t + (if a < 0 then 1 else 0) ∧
    Int.fract (x - a * t) = -(a * t) + (if 0 < a then 1 else 0) := by
  rw [sub_eq_add_neg, fract_int_shift x (a * t) hx, fract_int_shift x (-(a * t)) hx]
  rcases lt_or_gt_of_ne ha with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]
    rw [abs_of_neg h, neg_mul] at hs
    have h1 : a * t < 0 := mul_neg_of_neg_of_pos h ht
    constructor
    · have e := Int.fract_add_one (a * t)
      have e2 : Int.fract (a * t + 1) = a * t + 1 :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      linarith
    · rw [add_zero]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · rw [if_neg (not_lt.mpr h.le), if_pos h]
    rw [abs_of_pos h] at hs
    have h1 : 0 < a * t := mul_pos h ht
    constructor
    · rw [add_zero]
      exact Int.fract_eq_self.mpr ⟨by linarith, hs⟩
    · have e := Int.fract_add_one (-(a * t))
      have e2 : Int.fract (-(a * t) + 1) = -(a * t) + 1 :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      linarith

/-- Scope: if `D(c) = -1` then every argument `αᵢ + nᵢ c` is integral, every slope
is nonzero, and there is `δ > 0` such that for all `0 < t < δ`,
`D(c - t) = #{nᵢ > 0} - 1` and `D(c + t) = #{nᵢ < 0} - 1`. No limits are assumed. -/
theorem wall_tie {m : ℕ} (α n : Fin m → ℚ)
    (hconst : ∀ i, n i = 0 → Int.fract (α i) ≠ 0)
    (hsum : ∑ i, n i = 0) (c : ℚ) (hc : D α n c = -1) :
    (∀ i, Int.fract (α i + n i * c) = 0) ∧ (∀ i, n i ≠ 0) ∧
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      D α n (c - t) = (posCount n : ℚ) - 1 ∧ D α n (c + t) = (negCount n : ℚ) - 1 := by
  have hs0 : ∑ i, Int.fract (α i + n i * c) = 0 := by
    unfold D at hc; linarith
  have h0 : ∀ i, Int.fract (α i + n i * c) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Int.fract_nonneg _)).mp hs0 i
      (Finset.mem_univ i)
  have hn : ∀ i, n i ≠ 0 := by
    intro i hi
    apply hconst i hi
    have := h0 i
    rw [hi, zero_mul, add_zero] at this
    exact this
  refine ⟨h0, hn, ?_⟩
  set S := ∑ i, |n i| with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg (n j))
  refine ⟨1 / (1 + S), div_pos one_pos (by linarith), ?_⟩
  intro t ht htd
  have htS : t * (1 + S) < 1 := (lt_div_iff₀ (by linarith)).mp htd
  have hsmall : ∀ i, |n i| * t < 1 := by
    intro i
    have hle : |n i| ≤ S :=
      Finset.single_le_sum (f := fun j => |n j|) (fun j _ => abs_nonneg (n j))
        (Finset.mem_univ i)
    have h1 : |n i| * t ≤ S * t := mul_le_mul_of_nonneg_right hle ht.le
    have h2 : t * (1 + S) = t + S * t := by ring
    linarith
  constructor
  · unfold D posCount
    have key : ∑ i, Int.fract (α i + n i * (c - t))
        = ∑ i, (-(n i * t) + if 0 < n i then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl (fun i _ => by
        rw [show α i + n i * (c - t) = (α i + n i * c) - n i * t by ring]
        exact (step _ _ _ (h0 i) (hn i) ht (hsmall i)).2)
    rw [key, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum,
      zero_mul, neg_zero, zero_add, Finset.sum_boole]
  · unfold D negCount
    have key : ∑ i, Int.fract (α i + n i * (c + t))
        = ∑ i, (n i * t + if n i < 0 then (1 : ℚ) else 0) :=
      Finset.sum_congr rfl (fun i _ => by
        rw [show α i + n i * (c + t) = (α i + n i * c) + n i * t by ring]
        exact (step _ _ _ (h0 i) (hn i) ht (hsmall i)).1)
    rw [key, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, zero_add,
      Finset.sum_boole]

/-- Scope: under the same hypotheses with at least three terms, `D` is strictly
positive on a whole one-sided interval `(c - δ, c)` or `(c, c + δ)`. -/
theorem wall_tie_side_positive {m : ℕ} (hm : 3 ≤ m) (α n : Fin m → ℚ)
    (hconst : ∀ i, n i = 0 → Int.fract (α i) ≠ 0)
    (hsum : ∑ i, n i = 0) (c : ℚ) (hc : D α n c = -1) :
    ∃ δ > 0, (∀ t, 0 < t → t < δ → 0 < D α n (c - t)) ∨
      (∀ t, 0 < t → t < δ → 0 < D α n (c + t)) := by
  obtain ⟨_, hn, δ, hδ, hD⟩ := wall_tie α n hconst hsum c hc
  have hcard : posCount n + negCount n = m := by
    have hU : (Finset.univ.filter (fun i => 0 < n i)) ∪
        (Finset.univ.filter (fun i => n i < 0)) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases lt_or_gt_of_ne (hn i) with h | h
      · exact Or.inr ⟨Finset.mem_univ i, h⟩
      · exact Or.inl ⟨Finset.mem_univ i, h⟩
    have hI : ((Finset.univ.filter (fun i => 0 < n i)) ∩
        (Finset.univ.filter (fun i => n i < 0))).card = 0 := by
      by_contra h
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
      linarith [hi.1.2, hi.2.2]
    have h1 := Finset.card_union_add_card_inter
      (Finset.univ.filter (fun i => 0 < n i)) (Finset.univ.filter (fun i => n i < 0))
    rw [hU, hI, Finset.card_univ, Fintype.card_fin] at h1
    unfold posCount negCount
    omega
  refine ⟨δ, hδ, ?_⟩
  by_cases hP : 2 ≤ posCount n
  · left
    intro t ht htd
    rw [(hD t ht htd).1]
    have : (2 : ℚ) ≤ (posCount n : ℚ) := by exact_mod_cast hP
    linarith
  · right
    have hN : 2 ≤ negCount n := by omega
    intro t ht htd
    rw [(hD t ht htd).2]
    have : (2 : ℚ) ≤ (negCount n : ℚ) := by exact_mod_cast hN
    linarith

end WallTie

#print axioms WallTie.wall_tie
#print axioms WallTie.wall_tie_side_positive
