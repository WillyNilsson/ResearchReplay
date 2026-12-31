import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QTypeRounding

Row-level rounding step of "Rounding without a lower bound on target probabilities".

A row is `W : Fin K → ℝ`, nonnegative, summing to one. `k` is the row length and
`p` the pivot. The counts are `⌊k W_y⌋` off the pivot, and the pivot receives the
remainder. `V = counts / k` is the rounded conditional type.

Formalized here:
* the counts are naturals summing to `k`;
* off-pivot decrements `k W_y - c_y` lie in `[0,1)`;
* the pivot increase lies in `[0, K-1]`;
* no support is introduced off the pivot;
* the pivot has probability `≥ 1/(K(n+1))`, both for a maximizing pivot of a
  probability row and for a smoothed row `(1-ε)q' + ε U` with `ε = 1/(n+1)`;
* the cross-entropy increase bound
  `k (CE(V,S) - CE(W,S)) ≤ (K-1) log(K(n+1))` (natural log), with support
  preservation (no forbidden zero of `S` is hit by `V`);
* the entropy loss bound `k (H(W) - H(V)) ≤ (K-1)(log k + 1/e) + (K-1)`.

The minimax / multinomial counting parts of the manuscript are out of scope.
-/

namespace QTypeRounding

open Finset

lemma mul_div_self' (a c : ℝ) (hc : c ≠ 0) : c * a / c = a := by
  first
  | exact mul_div_cancel_left₀ a hc
  | field_simp

lemma mul_div_self'' (a c : ℝ) (hc : c ≠ 0) : c * (a / c) = a := by
  rw [← mul_div_assoc]; exact mul_div_self' a c hc

lemma sum_erase_eq {K : ℕ} (f : Fin K → ℝ) (p : Fin K) :
    f p + ∑ z ∈ univ.erase p, f z = ∑ z, f z :=
  Finset.add_sum_erase _ _ (mem_univ p)

lemma erase_sum_le_const {K : ℕ} (f : Fin K → ℝ) (p : Fin K) (c : ℝ)
    (hf : ∀ z ∈ univ.erase p, f z ≤ c) :
    ∑ z ∈ univ.erase p, f z ≤ ((K:ℝ) - 1) * c := by
  have h1 : ∑ z ∈ univ.erase p, f z ≤ ∑ z ∈ univ.erase p, c := Finset.sum_le_sum hf
  have h2 : c + ∑ z ∈ univ.erase p, c = ∑ z : Fin K, c :=
    Finset.add_sum_erase _ (fun _ => c) (mem_univ p)
  have h3 : ∑ z : Fin K, c = (K:ℝ) * c := by simp
  linarith

/-- Sum of the off-pivot floors. -/
noncomputable def offSum {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K) : ℕ :=
  ∑ z ∈ univ.erase p, ⌊(k:ℝ) * W z⌋₊

/-- The rounded counts: floors off the pivot, remainder on the pivot. -/
noncomputable def cnt {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K) (y : Fin K) : ℕ :=
  if y = p then k - offSum k W p else ⌊(k:ℝ) * W y⌋₊

/-- The rounded conditional type. -/
noncomputable def V {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K) (y : Fin K) : ℝ :=
  (cnt k W p y : ℝ) / k

/-- Cross entropy `-∑ X_y log S_y` (natural log). -/
noncomputable def crossEnt {K : ℕ} (X S : Fin K → ℝ) : ℝ :=
  -∑ y, X y * Real.log (S y)

/-- Shannon entropy `∑ h(X_y)` with `h(z) = -z log z`. -/
noncomputable def ent {K : ℕ} (X : Fin K → ℝ) : ℝ :=
  ∑ y, -(X y * Real.log (X y))

lemma sum_erase_mul {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW1 : ∑ y, W y = 1) :
    ∑ z ∈ univ.erase p, (k:ℝ) * W z = k * (1 - W p) := by
  rw [← Finset.mul_sum]
  have h := sum_erase_eq W p
  rw [hW1] at h
  have h' : ∑ z ∈ univ.erase p, W z = 1 - W p := by linarith
  rw [h']

lemma offSum_cast_le {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∑ y, W y = 1) :
    (offSum k W p : ℝ) ≤ k * (1 - W p) := by
  rw [offSum, Nat.cast_sum]
  have h2 : ∑ z ∈ univ.erase p, ((⌊(k:ℝ) * W z⌋₊ : ℕ) : ℝ)
      ≤ ∑ z ∈ univ.erase p, (k:ℝ) * W z :=
    Finset.sum_le_sum (fun z _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (hW0 z)))
  linarith [sum_erase_mul k W p hW1]

lemma offSum_le {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∑ y, W y = 1) :
    offSum k W p ≤ k := by
  have h := offSum_cast_le k W p hW0 hW1
  have h2 : 0 ≤ (k:ℝ) * W p := mul_nonneg (Nat.cast_nonneg k) (hW0 p)
  have h3 : (offSum k W p : ℝ) ≤ k := by linarith
  exact_mod_cast h3

lemma cnt_pivot {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K) :
    cnt k W p p = k - offSum k W p := by
  simp [cnt]

lemma cnt_off {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K) (y : Fin K) (hy : y ≠ p) :
    cnt k W p y = ⌊(k:ℝ) * W y⌋₊ := by
  simp [cnt, hy]

theorem cnt_sum {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∑ y, W y = 1) :
    ∑ y, cnt k W p y = k := by
  rw [← Finset.add_sum_erase univ (cnt k W p) (mem_univ p)]
  have hs : ∑ y ∈ univ.erase p, cnt k W p y = offSum k W p := by
    unfold offSum
    apply Finset.sum_congr rfl
    intro y hy
    exact cnt_off k W p y (Finset.ne_of_mem_erase hy)
  rw [hs, cnt_pivot k W p]
  exact Nat.sub_add_cancel (offSum_le k W p hW0 hW1)

theorem off_decrement {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW0 : ∀ y, 0 ≤ W y) (y : Fin K) (hy : y ≠ p) :
    0 ≤ (k:ℝ) * W y - cnt k W p y ∧ (k:ℝ) * W y - cnt k W p y < 1 := by
  rw [cnt_off k W p y hy]
  constructor
  · have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (hW0 y)); linarith
  · have := Nat.lt_floor_add_one ((k:ℝ) * W y); linarith

theorem pivot_increase {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∑ y, W y = 1) :
    0 ≤ (cnt k W p p : ℝ) - k * W p ∧ (cnt k W p p : ℝ) - k * W p ≤ (K:ℝ) - 1 := by
  have hc : (cnt k W p p : ℝ) = k - offSum k W p := by
    rw [cnt_pivot k W p, Nat.cast_sub (offSum_le k W p hW0 hW1)]
  have hle := offSum_cast_le k W p hW0 hW1
  have hsum : ∑ z ∈ univ.erase p, ((k:ℝ) * W z - (⌊(k:ℝ) * W z⌋₊ : ℝ))
      ≤ ((K:ℝ) - 1) * 1 := by
    apply erase_sum_le_const _ p 1
    intro z _
    have := Nat.lt_floor_add_one ((k:ℝ) * W z)
    linarith
  have heq : ∑ z ∈ univ.erase p, ((k:ℝ) * W z - (⌊(k:ℝ) * W z⌋₊ : ℝ))
      = k * (1 - W p) - offSum k W p := by
    rw [Finset.sum_sub_distrib, sum_erase_mul k W p hW1, offSum, Nat.cast_sum]
  constructor <;> linarith

theorem no_new_support {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (y : Fin K) (hy : y ≠ p) (h0 : W y = 0) : cnt k W p y = 0 := by
  rw [cnt_off k W p y hy, h0, mul_zero, Nat.floor_zero]

-- Scope: combinatorial properties of the rounding (counts sum to k, off-pivot
-- decrements in [0,1), pivot increase in [0,K-1], no new off-pivot support).
theorem rounding_properties {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∑ y, W y = 1) :
    (∑ y, cnt k W p y = k) ∧
    (∀ y, y ≠ p → 0 ≤ (k:ℝ) * W y - cnt k W p y ∧ (k:ℝ) * W y - cnt k W p y < 1) ∧
    (0 ≤ (cnt k W p p : ℝ) - k * W p ∧ (cnt k W p p : ℝ) - k * W p ≤ (K:ℝ) - 1) ∧
    (∀ y, y ≠ p → W y = 0 → cnt k W p y = 0) :=
  ⟨cnt_sum k W p hW0 hW1, fun y hy => off_decrement k W p hW0 y hy,
    pivot_increase k W p hW0 hW1, fun y hy h0 => no_new_support k W p y hy h0⟩

lemma K_pos {K : ℕ} (p : Fin K) : (0:ℝ) < K := by
  have h : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  exact_mod_cast h

lemma one_le_K {K : ℕ} (p : Fin K) : (1:ℝ) ≤ K := by
  have h : 1 ≤ K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  exact_mod_cast h

/-- Pivot maximizing a probability row has probability `≥ 1/(K(n+1))`. -/
theorem pivot_ge_of_max {K : ℕ} (P : Fin K → ℝ) (p : Fin K) (n : ℕ)
    (hP1 : ∑ y, P y = 1) (hmax : ∀ y, P y ≤ P p) :
    1 / ((K:ℝ) * ((n:ℝ) + 1)) ≤ P p := by
  have hK := K_pos p
  have h1 : ∑ y, P y ≤ ∑ y : Fin K, P p := Finset.sum_le_sum (fun y _ => hmax y)
  have h2 : ∑ y : Fin K, P p = (K:ℝ) * P p := by simp
  have hn : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hKn : (0:ℝ) < (K:ℝ) * ((n:ℝ) + 1) := mul_pos hK (by linarith)
  rw [div_le_iff₀ hKn]
  have hKP : 1 ≤ (K:ℝ) * P p := by linarith
  have h3 : (K:ℝ) * P p * 1 ≤ (K:ℝ) * P p * ((n:ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hn (by linarith)
  linarith

/-- Smoothed rows `(1-ε) q' + ε/K`, `ε = 1/(n+1)`, have entries `≥ 1/(K(n+1))`. -/
theorem smoothed_ge {K : ℕ} (q q' : Fin K → ℝ) (n : ℕ) (hq' : ∀ y, 0 ≤ q' y)
    (hq : ∀ y, q y = (1 - 1 / ((n:ℝ) + 1)) * q' y + 1 / ((n:ℝ) + 1) / K) (y : Fin K) :
    1 / ((K:ℝ) * ((n:ℝ) + 1)) ≤ q y := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h1 : 0 ≤ 1 - 1 / ((n:ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hn]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h2 : 1 / ((n:ℝ) + 1) / K = 1 / ((K:ℝ) * ((n:ℝ) + 1)) := by
    rw [div_div, mul_comm]
  rw [hq y, h2]
  linarith [mul_nonneg h1 (hq' y)]

/-- No forbidden zero: if `S` vanishes only where `W` does and `S p > 0`,
then `S` vanishes only where `V` does. -/
theorem support_preserved {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K) (S : Fin K → ℝ)
    (hSp : 0 < S p) (hsupp : ∀ y, W y ≠ 0 → S y ≠ 0) (y : Fin K)
    (hV : V k W p y ≠ 0) : S y ≠ 0 := by
  by_cases hy : y = p
  · rw [hy]; exact hSp.ne'
  · apply hsupp y
    intro h0
    apply hV
    unfold V
    rw [no_new_support k W p y hy h0]
    simp

-- Scope: cross-entropy increase bound for one row, natural log,
-- for any target row S with entries in [0,1] and pivot probability ≥ 1/(K(n+1)).
theorem cross_entropy_increase {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∑ y, W y = 1) (hk : 0 < k)
    (S : Fin K → ℝ) (n : ℕ) (hS0 : ∀ y, 0 ≤ S y) (hS1 : ∀ y, S y ≤ 1)
    (hSp : 1 / ((K:ℝ) * ((n:ℝ) + 1)) ≤ S p) :
    (k:ℝ) * (crossEnt (V k W p) S - crossEnt W S)
      ≤ ((K:ℝ) - 1) * Real.log ((K:ℝ) * ((n:ℝ) + 1)) := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : ∀ y, (k:ℝ) * V k W p y = cnt k W p y := fun y => by
    unfold V; exact mul_div_self'' _ _ hk0
  have key : (k:ℝ) * (crossEnt (V k W p) S - crossEnt W S)
      = ∑ y, ((k:ℝ) * W y - cnt k W p y) * Real.log (S y) := by
    have h : ∑ y, ((k:ℝ) * W y - cnt k W p y) * Real.log (S y)
        = (k:ℝ) * ∑ y, W y * Real.log (S y)
          - (k:ℝ) * ∑ y, V k W p y * Real.log (S y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      rw [← e y]; ring
    rw [h]; unfold crossEnt; ring
  have hsplit : ((k:ℝ) * W p - cnt k W p p) * Real.log (S p)
      + ∑ y ∈ univ.erase p, ((k:ℝ) * W y - cnt k W p y) * Real.log (S y)
      = ∑ y, ((k:ℝ) * W y - cnt k W p y) * Real.log (S y) :=
    sum_erase_eq (fun y => ((k:ℝ) * W y - cnt k W p y) * Real.log (S y)) p
  have hoff : ∑ y ∈ univ.erase p, ((k:ℝ) * W y - cnt k W p y) * Real.log (S y) ≤ 0 := by
    apply Finset.sum_nonpos
    intro y hy
    have hyp := Finset.ne_of_mem_erase hy
    have h1 := (off_decrement k W p hW0 y hyp).1
    have h2 := Real.log_nonpos (hS0 y) (hS1 y)
    nlinarith [mul_nonneg h1 (neg_nonneg.mpr h2)]
  have hpiv := pivot_increase k W p hW0 hW1
  have hK1 : (0:ℝ) ≤ (K:ℝ) - 1 := by linarith [one_le_K p]
  have hn : (0:ℝ) < (n:ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hKn : (0:ℝ) < (K:ℝ) * ((n:ℝ) + 1) := mul_pos (K_pos p) hn
  have hlog1 : -Real.log (S p) ≤ Real.log ((K:ℝ) * ((n:ℝ) + 1)) := by
    have h := Real.log_le_log (one_div_pos.mpr hKn) hSp
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog0 : 0 ≤ -Real.log (S p) := neg_nonneg.mpr (Real.log_nonpos (hS0 p) (hS1 p))
  have a1 : ((cnt k W p p : ℝ) - k * W p) * (-Real.log (S p))
      ≤ ((K:ℝ) - 1) * (-Real.log (S p)) := mul_le_mul_of_nonneg_right hpiv.2 hlog0
  have a2 : ((K:ℝ) - 1) * (-Real.log (S p))
      ≤ ((K:ℝ) - 1) * Real.log ((K:ℝ) * ((n:ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hlog1 hK1
  rw [key, ← hsplit]
  linarith

-- Scope: the same bound for S = P with the pivot maximizing the probability row P.
theorem cross_entropy_increase_max_pivot {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∑ y, W y = 1) (hk : 0 < k)
    (P : Fin K → ℝ) (n : ℕ) (hP0 : ∀ y, 0 ≤ P y) (hP1 : ∑ y, P y = 1)
    (hmax : ∀ y, P y ≤ P p) :
    (k:ℝ) * (crossEnt (V k W p) P - crossEnt W P)
      ≤ ((K:ℝ) - 1) * Real.log ((K:ℝ) * ((n:ℝ) + 1)) := by
  have hS1 : ∀ y, P y ≤ 1 := fun y => by
    have := Finset.single_le_sum (f := P) (fun i _ => hP0 i) (mem_univ y)
    linarith
  exact cross_entropy_increase k W p hW0 hW1 hk P n hP0 hS1
    (pivot_ge_of_max P p n hP1 hmax)

lemma log_le_mul_exp (y : ℝ) (hy : 0 < y) : Real.log y ≤ y * Real.exp (-1) := by
  have h := Real.add_one_le_exp (Real.log y - 1)
  rw [Real.exp_sub, Real.exp_log hy] at h
  have h2 : y / Real.exp 1 = y * Real.exp (-1) := by rw [Real.exp_neg, div_eq_mul_inv]
  linarith

lemma neg_mul_log_le (b : ℝ) (hb : 0 ≤ b) : -(b * Real.log b) ≤ Real.exp (-1) := by
  rcases hb.eq_or_lt with h | h
  · rw [← h]; simp only [zero_mul, neg_zero]; exact (Real.exp_pos _).le
  · have h1 := log_le_mul_exp b⁻¹ (inv_pos.mpr h)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hb
    have h3 : b * (b⁻¹ * Real.exp (-1)) = Real.exp (-1) := by
      rw [← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
    linarith

lemma mul_log_le_mul_log_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a ≤ a * Real.log (a + b) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha

/-- Subadditivity of `h(z) = -z log z`. -/
lemma h_subadd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -((a + b) * Real.log (a + b)) ≤ -(a * Real.log a) + -(b * Real.log b) := by
  have h1 := mul_log_le_mul_log_add a b ha hb
  have h2 := mul_log_le_mul_log_add b a hb ha
  rw [add_comm b a] at h2
  nlinarith [h1, h2]

/-- Pivot: `h(w) - h(v) ≤ v - w` for `0 ≤ w ≤ v ≤ 1` (from `h' ≥ -1`). -/
lemma pivot_ent (w v : ℝ) (hw : 0 ≤ w) (hwv : w ≤ v) (hv1 : v ≤ 1) :
    v * Real.log v - w * Real.log w ≤ v - w := by
  have hv0 : 0 ≤ v := le_trans hw hwv
  have hlv := Real.log_nonpos hv0 hv1
  rcases hw.eq_or_lt with h | h
  · rw [← h]; nlinarith [mul_nonneg hv0 (neg_nonneg.mpr hlv)]
  · have hvpos : 0 < v := lt_of_lt_of_le h hwv
    have h1 := Real.log_le_sub_one_of_pos (div_pos hvpos h)
    rw [Real.log_div hvpos.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    have e : w * (v / w) = v := mul_div_self'' v w h.ne'
    have h3 : (v - w) * Real.log v ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwv) (neg_nonneg.mpr hlv)]
    nlinarith [h2, e, h3]

/-- `k h(b/k) ≤ log k + 1/e` for `0 ≤ b ≤ 1`, `k ≥ 1`. -/
lemma scaled_h (k b : ℝ) (hk : 1 ≤ k) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    k * (-((b / k) * Real.log (b / k))) ≤ Real.log k + Real.exp (-1) := by
  have hlk := Real.log_nonneg hk
  have hk0 : k ≠ 0 := (by linarith : (0:ℝ) < k).ne'
  rcases hb0.eq_or_lt with h | h
  · rw [← h, zero_div, zero_mul, neg_zero, mul_zero]
    linarith [Real.exp_pos (-1)]
  · rw [Real.log_div h.ne' hk0]
    have e : k * (b / k) = b := mul_div_self'' b k hk0
    have h1 : k * (-(b / k * (Real.log b - Real.log k)))
        = -(b * Real.log b) + b * Real.log k := by
      have h' : k * (-(b / k * (Real.log b - Real.log k)))
          = -((k * (b / k)) * (Real.log b - Real.log k)) := by ring
      rw [h', e]; ring
    have h2 := neg_mul_log_le b hb0
    have h3 : b * Real.log k ≤ 1 * Real.log k := mul_le_mul_of_nonneg_right hb1 hlk
    rw [h1]; linarith

-- Scope: entropy loss of one row under the rounding,
-- k (H(W) - H(V)) ≤ (K-1)(log k + 1/e) + (K-1), natural log.
theorem entropy_loss {K : ℕ} (k : ℕ) (W : Fin K → ℝ) (p : Fin K)
    (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∑ y, W y = 1) (hk : 0 < k) :
    (k:ℝ) * (ent W - ent (V k W p))
      ≤ ((K:ℝ) - 1) * (Real.log k + Real.exp (-1)) + ((K:ℝ) - 1) := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hk1n : 1 ≤ k := hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk1n
  have e : ∀ y, (k:ℝ) * V k W p y = cnt k W p y := fun y => by
    unfold V; exact mul_div_self'' _ _ hk0
  have key : (k:ℝ) * (ent W - ent (V k W p))
      = ∑ y, (k:ℝ) * (-(W y * Real.log (W y)) - -(V k W p y * Real.log (V k W p y))) := by
    unfold ent
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have hsplit : (k:ℝ) * (-(W p * Real.log (W p)) - -(V k W p p * Real.log (V k W p p)))
      + ∑ y ∈ univ.erase p,
          (k:ℝ) * (-(W y * Real.log (W y)) - -(V k W p y * Real.log (V k W p y)))
      = ∑ y, (k:ℝ) * (-(W y * Real.log (W y)) - -(V k W p y * Real.log (V k W p y))) :=
    sum_erase_eq
      (fun y => (k:ℝ) * (-(W y * Real.log (W y)) - -(V k W p y * Real.log (V k W p y)))) p
  have hoff : ∑ y ∈ univ.erase p,
      (k:ℝ) * (-(W y * Real.log (W y)) - -(V k W p y * Real.log (V k W p y)))
      ≤ ((K:ℝ) - 1) * (Real.log k + Real.exp (-1)) := by
    apply erase_sum_le_const _ p
    intro y hy
    have hyp := Finset.ne_of_mem_erase hy
    obtain ⟨hd0, hd1⟩ := off_decrement k W p hW0 y hyp
    have hu : W y - V k W p y = ((k:ℝ) * W y - cnt k W p y) / k := by
      rw [← e y, ← mul_sub, mul_div_self' _ _ hk0]
    have hVnn : 0 ≤ V k W p y := by
      unfold V; exact div_nonneg (Nat.cast_nonneg _) hkpos.le
    have hsub := h_subadd (V k W p y) (W y - V k W p y) hVnn
      (by rw [hu]; exact div_nonneg hd0 hkpos.le)
    rw [show V k W p y + (W y - V k W p y) = W y by ring] at hsub
    have hsc := scaled_h k ((k:ℝ) * W y - cnt k W p y) hk1 hd0 hd1.le
    rw [← hu] at hsc
    have hm := mul_le_mul_of_nonneg_left hsub hkpos.le
    nlinarith [hm, hsc]
  have hpiv := pivot_increase k W p hW0 hW1
  have hcle : cnt k W p p ≤ k := by rw [cnt_pivot k W p]; exact Nat.sub_le _ _
  have hVp1 : V k W p p ≤ 1 := by
    unfold V; rw [div_le_one hkpos]; exact_mod_cast hcle
  have hWVp : W p ≤ V k W p p := by nlinarith [e p, hpiv.1, hkpos]
  have hpe := pivot_ent (W p) (V k W p p) (hW0 p) hWVp hVp1
  have hm := mul_le_mul_of_nonneg_left hpe hkpos.le
  rw [key, ← hsplit]
  linarith [hm, hoff, hpiv.2, e p]

end QTypeRounding

#print axioms QTypeRounding.rounding_properties
#print axioms QTypeRounding.pivot_ge_of_max
#print axioms QTypeRounding.smoothed_ge
#print axioms QTypeRounding.support_preserved
#print axioms QTypeRounding.cross_entropy_increase
#print axioms QTypeRounding.cross_entropy_increase_max_pivot
#print axioms QTypeRounding.entropy_loss
