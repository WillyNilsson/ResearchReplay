import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TiltCovariance

This file formalizes the threshold-counting arithmetic of Section 6 of `center.tex`
(and of Section 10 of `tilt.tex`).

Scope. The existence of the filtration (the rank-obstruction input from the companion
note) is NOT formalized. Its consequences are isolated as explicit hypotheses:
* self-duality, stated as equality of negative tails in one degree with positive
  tails in the opposite degree;
* the differences `Δ(a,i) ≥ 0`, with `∑_i Δ(a,i) ≥ 1` at every level `a < M`.

Weights are actual integer weights `ω` on basis letters, with `|ω| ≤ M`. Tail
dimensions are actual counts of letters above a threshold.
-/

open Finset

namespace TiltCovariance

/-! ## Layer-cake identity for bounded integer weights -/

lemma sum_indicator_lt (w : ℤ) (M : ℕ) :
    (∑ a ∈ range M, (if (a : ℤ) < w then (1 : ℤ) else 0)) = min (max w 0) M := by
  induction M with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero]
    omega
  | succ M ih =>
    rw [sum_range_succ, ih]
    split_ifs with h <;> omega

/-- Positive part: `∑_{a<M} 1{a < w} = w` for `0 ≤ w ≤ M`. -/
theorem layer_cake_nonneg (w : ℤ) (M : ℕ) (h0 : 0 ≤ w) (h1 : w ≤ M) :
    (∑ a ∈ range M, (if (a : ℤ) < w then (1 : ℤ) else 0)) = w := by
  rw [sum_indicator_lt]
  omega

/-- Layer cake for a bounded integer weight: positive part minus negative part. -/
theorem layer_cake (w : ℤ) (M : ℕ) (hw : |w| ≤ M) :
    (∑ a ∈ range M, ((if (a : ℤ) < w then (1 : ℤ) else 0)
        - (if w < -(a : ℤ) then (1 : ℤ) else 0))) = w := by
  rw [sum_sub_distrib, sum_indicator_lt]
  have h2 : (∑ a ∈ range M, (if w < -(a : ℤ) then (1 : ℤ) else 0))
      = min (max (-w) 0) M := by
    rw [← sum_indicator_lt]
    refine sum_congr rfl (fun a _ => ?_)
    by_cases h : (a : ℤ) < -w
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [h2]
  have := abs_le.mp hw
  omega

section Weights

variable {α ι : Type*}

/-- Number of letters in `S` with weight `> a`, i.e. `dim F^{a+1}` in that degree. -/
def posTail (ω : α → ℤ) (S : Finset α) (a : ℕ) : ℕ :=
  (S.filter (fun x => (a : ℤ) < ω x)).card

/-- Number of letters in `S` with weight `< -a`. -/
def negTail (ω : α → ℤ) (S : Finset α) (a : ℕ) : ℕ :=
  (S.filter (fun x => ω x < -(a : ℤ))).card

/-- Total (unnormalized) weight of the letters in `S`. -/
def degWeight (ω : α → ℤ) (S : Finset α) : ℤ := ∑ x ∈ S, ω x

/-- `Δ(a,i) = dim F^{a+1}_{2n-i} - dim F^{a+1}_i`, where `U i` holds the letters of
degree `2n-i` and `V i` holds the letters of degree `i`. -/
def tailDiff (ω : α → ℤ) (U V : ι → Finset α) (a : ℕ) (i : ι) : ℤ :=
  (posTail ω (U i) a : ℤ) - posTail ω (V i) a

/-- Layer cake in one degree: total weight = ∑ over thresholds of (pos tail − neg tail). -/
theorem finset_layer_cake (ω : α → ℤ) (S : Finset α) (M : ℕ)
    (hb : ∀ x ∈ S, |ω x| ≤ M) :
    ∑ x ∈ S, ω x = ∑ a ∈ range M, ((posTail ω S a : ℤ) - negTail ω S a) := by
  have h1 : ∀ a : ℕ, (posTail ω S a : ℤ)
      = ∑ x ∈ S, (if (a : ℤ) < ω x then (1 : ℤ) else 0) := by
    intro a
    unfold posTail
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  have h2 : ∀ a : ℕ, (negTail ω S a : ℤ)
      = ∑ x ∈ S, (if ω x < -(a : ℤ) then (1 : ℤ) else 0) := by
    intro a
    unfold negTail
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  calc ∑ x ∈ S, ω x
      = ∑ x ∈ S, ∑ a ∈ range M, ((if (a : ℤ) < ω x then (1 : ℤ) else 0)
          - (if ω x < -(a : ℤ) then (1 : ℤ) else 0)) :=
        sum_congr rfl (fun x hx => (layer_cake _ _ (hb x hx)).symm)
    _ = ∑ a ∈ range M, ∑ x ∈ S, ((if (a : ℤ) < ω x then (1 : ℤ) else 0)
          - (if ω x < -(a : ℤ) then (1 : ℤ) else 0)) := sum_comm
    _ = ∑ a ∈ range M, ((posTail ω S a : ℤ) - negTail ω S a) :=
        sum_congr rfl (fun a _ => by rw [h1, h2, sum_sub_distrib])

lemma real_bound (N : ℤ) (M : ℕ) (hM : 0 < M) (b : ℝ) (hb : 0 < b)
    (h : (M : ℤ) ≤ N) : ((2 * N : ℤ) : ℝ) / (M * b) ≥ 2 / b := by
  have hR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
  have hMb : 0 < (M : ℝ) * b := mul_pos (by exact_mod_cast hM) hb
  rw [ge_iff_le, le_div_iff₀ hMb]
  have e : 2 / b * ((M : ℝ) * b) = 2 * (M : ℝ) * (b / b) := by ring
  rw [e, div_self hb.ne', mul_one]
  push_cast
  linarith

/-- Scope: the exact covariance identity of Section 6 and its lower bound `2/b`.

Here `I` indexes the lower degrees `i < n`, with distances `d i = n - i ≥ 1`. The
weights `ω` are bounded by `M`, and `U i` / `V i` are the letters in degrees `2n-i` / `i`.
Self-duality is assumed in the form negative tail = opposite positive tail.

The covariance of degree offset and normalized weight is
`(1/(M b)) ∑_i d_i (W_{2n-i} − W_i)`. We prove that it equals
`(2/(M b)) ∑_{a<M} ∑_i d_i Δ(a,i)`, in integer form, and that it is `≥ 2/b`. -/
theorem covariance_identity_and_bound
    (I : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ I, 1 ≤ d i)
    (ω : α → ℤ) (U V : ι → Finset α) (M : ℕ) (hM : 0 < M)
    (hU : ∀ i ∈ I, ∀ x ∈ U i, |ω x| ≤ M)
    (hV : ∀ i ∈ I, ∀ x ∈ V i, |ω x| ≤ M)
    (hdualV : ∀ i ∈ I, ∀ a < M, negTail ω (V i) a = posTail ω (U i) a)
    (hdualU : ∀ i ∈ I, ∀ a < M, negTail ω (U i) a = posTail ω (V i) a)
    (hnn : ∀ a < M, ∀ i ∈ I, 0 ≤ tailDiff ω U V a i)
    (hsum : ∀ a < M, 1 ≤ ∑ i ∈ I, tailDiff ω U V a i)
    (b : ℝ) (hb : 0 < b) :
    (∑ i ∈ I, (d i : ℤ) * (degWeight ω (U i) - degWeight ω (V i))
        = 2 * ∑ a ∈ range M, ∑ i ∈ I, (d i : ℤ) * tailDiff ω U V a i) ∧
    (((∑ i ∈ I, (d i : ℤ) * (degWeight ω (U i) - degWeight ω (V i)) : ℤ) : ℝ)
        / (M * b) ≥ 2 / b) := by
  have key : ∀ i ∈ I, degWeight ω (U i) - degWeight ω (V i)
      = 2 * ∑ a ∈ range M, tailDiff ω U V a i := by
    intro i hi
    have e1 : ∑ a ∈ range M, ((posTail ω (U i) a : ℤ) - negTail ω (U i) a)
        = ∑ a ∈ range M, tailDiff ω U V a i :=
      sum_congr rfl (fun a ha => by
        unfold tailDiff
        rw [hdualU i hi a (mem_range.mp ha)])
    have e2 : ∑ a ∈ range M, ((posTail ω (V i) a : ℤ) - negTail ω (V i) a)
        = -∑ a ∈ range M, tailDiff ω U V a i := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun a ha => ?_)
      unfold tailDiff
      rw [hdualV i hi a (mem_range.mp ha)]
      ring
    unfold degWeight
    rw [finset_layer_cake ω (U i) M (hU i hi), finset_layer_cake ω (V i) M (hV i hi),
      e1, e2]
    ring
  have hid : ∑ i ∈ I, (d i : ℤ) * (degWeight ω (U i) - degWeight ω (V i))
      = 2 * ∑ a ∈ range M, ∑ i ∈ I, (d i : ℤ) * tailDiff ω U V a i := by
    calc ∑ i ∈ I, (d i : ℤ) * (degWeight ω (U i) - degWeight ω (V i))
        = ∑ i ∈ I, ∑ a ∈ range M, 2 * ((d i : ℤ) * tailDiff ω U V a i) :=
          sum_congr rfl (fun i hi => by
            rw [key i hi, mul_sum, mul_sum]
            refine sum_congr rfl (fun a _ => ?_)
            ring)
      _ = ∑ a ∈ range M, ∑ i ∈ I, 2 * ((d i : ℤ) * tailDiff ω U V a i) := sum_comm
      _ = 2 * ∑ a ∈ range M, ∑ i ∈ I, (d i : ℤ) * tailDiff ω U V a i := by
          rw [mul_sum]
          exact sum_congr rfl (fun a _ => by rw [mul_sum])
  have hlow : (M : ℤ) ≤ ∑ a ∈ range M, ∑ i ∈ I, (d i : ℤ) * tailDiff ω U V a i := by
    calc (M : ℤ) = ∑ a ∈ range M, (1 : ℤ) := by simp
      _ ≤ ∑ a ∈ range M, ∑ i ∈ I, tailDiff ω U V a i :=
          sum_le_sum (fun a ha => hsum a (mem_range.mp ha))
      _ ≤ ∑ a ∈ range M, ∑ i ∈ I, (d i : ℤ) * tailDiff ω U V a i :=
          sum_le_sum (fun a ha => sum_le_sum (fun i hi => by
            have h1 : (1 : ℤ) ≤ d i := by exact_mod_cast hd i hi
            have h2 := hnn a (mem_range.mp ha) i hi
            nlinarith))
  refine ⟨hid, ?_⟩
  rw [hid]
  exact real_bound _ M hM b hb hlow

end Weights

/-! ## The negative tilted mean estimate -/

lemma pow_le_of_le_one_aux (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (m k : ℕ) :
    x ^ (m + k) ≤ x ^ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ]
    have := pow_nonneg h0 (m + k)
    nlinarith

/-- Differences `x^(n-d) - x^(n+d)` dominate the case `d = 1`. -/
theorem diff_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    x ^ (n - 1) - x ^ (n + 1) ≤ x ^ (n - d) - x ^ (n + d) := by
  have a1 : x ^ (n - 1) ≤ x ^ (n - d) := by
    have e : n - 1 = (n - d) + (d - 1) := by omega
    rw [e]
    exact pow_le_of_le_one_aux x h0 h1 _ _
  have a2 : x ^ (n + d) ≤ x ^ (n + 1) := by
    have e : n + d = (n + 1) + (d - 1) := by omega
    rw [e]
    exact pow_le_of_le_one_aux x h0 h1 _ _
  linarith

theorem diff_ge_index (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n i : ℕ) (hi : i < n) :
    x ^ (n - 1) - x ^ (n + 1) ≤ x ^ i - x ^ (2 * n - i) := by
  have := diff_ge x h0 h1 n (n - i) (by omega) (by omega)
  rwa [show n - (n - i) = i by omega, show n + (n - i) = 2 * n - i by omega] at this

/-- `κ(x) > 0` for `0 < x < 1` and `n ≥ 1`. -/
theorem kappa_num_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) (hn : 1 ≤ n) :
    0 < x ^ (n - 1) - x ^ (n + 1) := by
  have e : n + 1 = (n - 1) + 2 := by omega
  rw [e, pow_add]
  have hp := pow_pos hx0 (n - 1)
  have : x ^ 2 < 1 := by nlinarith
  nlinarith

/-- Scope: the tilted mean estimate (8) of `tilt.tex` / Section 7 of `center.tex`.

Assume `0 < x < 1`, that the lower degrees `i < n` lie in `I`, and that the differences
satisfy `Δ(a,i) ≥ 0` with `∑_i Δ(a,i) ≥ 1` for every `a < M`. Then
`-(1/(M B)) ∑_a ∑_i (x^i - x^(2n-i)) Δ(a,i) ≤ -(x^(n-1) - x^(n+1))/B`. -/
theorem tilted_mean_le (n M : ℕ) (hM : 0 < M) (I : Finset ℕ) (hI : ∀ i ∈ I, i < n)
    (Δ : ℕ → ℕ → ℤ) (hnn : ∀ a < M, ∀ i ∈ I, 0 ≤ Δ a i)
    (hsum : ∀ a < M, 1 ≤ ∑ i ∈ I, Δ a i)
    (B x : ℝ) (hB : 0 < B) (hx0 : 0 < x) (hx1 : x < 1) :
    -(1 / (M * B)) * ∑ a ∈ range M, ∑ i ∈ I, (x ^ i - x ^ (2 * n - i)) * (Δ a i : ℝ)
      ≤ -((x ^ (n - 1) - x ^ (n + 1)) / B) := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = x ^ (n - 1) - x ^ (n + 1) := ⟨_, rfl⟩
  rw [← hk]
  have hk0 : 0 ≤ k := by
    rw [hk]
    have e : n + 1 = (n - 1) + (n + 1 - (n - 1)) := by omega
    have := pow_le_of_le_one_aux x hx0.le hx1.le (n - 1) (n + 1 - (n - 1))
    rw [← e] at this
    linarith
  have hS : (M : ℝ) * k
      ≤ ∑ a ∈ range M, ∑ i ∈ I, (x ^ i - x ^ (2 * n - i)) * (Δ a i : ℝ) := by
    calc (M : ℝ) * k = ∑ a ∈ range M, k * 1 := by simp
      _ ≤ ∑ a ∈ range M, k * ∑ i ∈ I, (Δ a i : ℝ) :=
          sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
            (by exact_mod_cast hsum a (mem_range.mp ha)) hk0)
      _ = ∑ a ∈ range M, ∑ i ∈ I, k * (Δ a i : ℝ) :=
          sum_congr rfl (fun a _ => by rw [mul_sum])
      _ ≤ ∑ a ∈ range M, ∑ i ∈ I, (x ^ i - x ^ (2 * n - i)) * (Δ a i : ℝ) :=
          sum_le_sum (fun a ha => sum_le_sum (fun i hi => by
            apply mul_le_mul_of_nonneg_right
            · rw [hk]
              exact diff_ge_index x hx0.le hx1.le n i (hI i hi)
            · exact_mod_cast hnn a (mem_range.mp ha) i hi))
  have hMB : 0 < (M : ℝ) * B := mul_pos (by exact_mod_cast hM) hB
  have h2 : k / B
      ≤ (∑ a ∈ range M, ∑ i ∈ I, (x ^ i - x ^ (2 * n - i)) * (Δ a i : ℝ)) / (M * B) := by
    rw [le_div_iff₀ hMB]
    have e : k / B * ((M : ℝ) * B) = (M : ℝ) * k * (B / B) := by ring
    rw [e, div_self hB.ne', mul_one]
    exact hS
  have e2 : -(1 / ((M : ℝ) * B))
        * ∑ a ∈ range M, ∑ i ∈ I, (x ^ i - x ^ (2 * n - i)) * (Δ a i : ℝ)
      = -((∑ a ∈ range M, ∑ i ∈ I, (x ^ i - x ^ (2 * n - i)) * (Δ a i : ℝ))
          / (M * B)) := by ring
  rw [e2]
  linarith

end TiltCovariance

#print axioms TiltCovariance.layer_cake
#print axioms TiltCovariance.finset_layer_cake
#print axioms TiltCovariance.covariance_identity_and_bound
#print axioms TiltCovariance.tilted_mean_le
