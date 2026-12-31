/-
  Module MQSquared (Willy Nilsson, "The obstruction", proof of Theorem 1).

  Manuscript statement being formalized.
    Let w(0) = 0 and w(t) = 2 + log(max(1,t)) for t > 0.
    (a) w satisfies the hypotheses of the logarithmic realization theorem
        (Theorem "log") with a = 1:
        w is nondecreasing on [0,∞), w(s) ≥ 1 for s > 0, and
        w(t) - w(s) ≤ log(t/s) for 0 < s ≤ t.
    (b) The ratio w(t)^2 / t is nonincreasing on [1,∞). It is stated without
        division as  s * w(t)^2 ≤ t * w(s)^2  for 1 ≤ s ≤ t.
    (c) Hence w(r+s)^2 ≤ w(r)^2 + w(s)^2 for r, s ≥ 1, in particular for
        positive integers. Multiply the ratio inequality by r and by s
        separately and add.
    (d) Hence, for any integer-valued metric d, the transformed distance
        D = (w ∘ d)^2 is again a metric. The zero distance is handled
        separately, using w(0) = 0.
    (e) Consequence for paths:
        D(x_0, x_j) ≤ Σ_{i<n} D(x_i, x_{i+1}) for every j ≤ n.

  What is formalized.
    All of (a)-(e) are fully proved.
    The ratio monotonicity (b) is proved without calculus. Set
    a = 2 + log s and d = log t - log s ≥ 0. Since a ≥ 2, we have
    a + d ≤ a (1 + d/2). Also (1 + d/2)^2 ≤ exp(d/2)^2 = exp d = t/s.

  What remains (not formalized here).
    The Banach-space parts of the manuscript are not formalized:
    - the cotype-two realization of Theorem "log",
    - the l2-sum construction,
    - the expanders,
    - the threshold-embedding obstruction.
    This file supplies only the metric-transformation step
    "the squared transformed distance is a metric", together with the
    path inequality behind maximal Markov type.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MQSquaredNilsson

/-- The transformation w(0) = 0, w(t) = 2 + log(max 1 t) for t ≠ 0. -/
noncomputable def w (t : ℝ) : ℝ := if t = 0 then 0 else 2 + Real.log (max 1 t)

theorem w_zero : w 0 = 0 := by
  simp [w]

theorem w_of_ne {t : ℝ} (ht : t ≠ 0) : w t = 2 + Real.log (max 1 t) := by
  simp [w, ht]

theorem w_of_pos {t : ℝ} (ht : 0 < t) : w t = 2 + Real.log (max 1 t) :=
  w_of_ne (ne_of_gt ht)

theorem w_of_one_le {t : ℝ} (ht : 1 ≤ t) : w t = 2 + Real.log t := by
  rw [w_of_ne (ne_of_gt (by linarith : (0:ℝ) < t)), max_eq_right ht]

theorem w_ge_two {t : ℝ} (ht : t ≠ 0) : 2 ≤ w t := by
  rw [w_of_ne ht]
  have := Real.log_nonneg (le_max_left 1 t)
  linarith

theorem w_nonneg (t : ℝ) : 0 ≤ w t := by
  by_cases ht : t = 0
  · rw [ht, w_zero]
  · linarith [w_ge_two ht]

/-- Hypothesis of Theorem "log" with a = 1: w(s) ≥ 1 for s > 0. -/
theorem w_ge_one_of_pos {s : ℝ} (hs : 0 < s) : 1 ≤ w s := by
  linarith [w_ge_two (ne_of_gt hs)]

/-- w is nondecreasing on [0, ∞). -/
theorem w_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : w s ≤ w t := by
  rcases eq_or_lt_of_le hs with h | h
  · rw [← h, w_zero]
    exact w_nonneg t
  · have ht : 0 < t := lt_of_lt_of_le h hst
    rw [w_of_pos h, w_of_pos ht]
    have h1 : (0:ℝ) < max 1 s := lt_of_lt_of_le one_pos (le_max_left _ _)
    have := Real.log_le_log h1 (max_le_max le_rfl hst)
    linarith

/-- Hypothesis of Theorem "log" with a = 1: w(t) - w(s) ≤ log(t/s). -/
theorem w_log_lip {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    w t - w s ≤ Real.log (t / s) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  rw [w_of_pos hs, w_of_pos ht, Real.log_div (ne_of_gt ht) (ne_of_gt hs)]
  rcases le_or_gt 1 s with h | h
  · rw [max_eq_right h, max_eq_right (le_trans h hst)]
    linarith
  · have hs1 : s ≤ 1 := le_of_lt h
    rw [max_eq_left hs1, Real.log_one]
    have hls : Real.log s ≤ 0 := by
      have := Real.log_le_log hs hs1
      rw [Real.log_one] at this
      exact this
    rcases le_or_gt 1 t with h' | h'
    · rw [max_eq_right h']
      linarith
    · have ht1 : t ≤ 1 := le_of_lt h'
      rw [max_eq_left ht1, Real.log_one]
      have := Real.log_le_log hs hst
      linarith

/-- Decreasing ratio: (2 + log t)^2 / t is nonincreasing on [1, ∞),
    stated without division. -/
theorem ratio_antitone {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    s * (2 + Real.log t) ^ 2 ≤ t * (2 + Real.log s) ^ 2 := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 + Real.log s := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Real.log t - Real.log s := ⟨_, rfl⟩
  have hla : 0 ≤ Real.log s := Real.log_nonneg hs
  have ha2 : 2 ≤ a := by rw [ha]; linarith
  have hd0 : 0 ≤ d := by
    have := Real.log_le_log hs0 hst
    rw [hd]; linarith
  have hb : 2 + Real.log t = a + d := by rw [ha, hd]; ring
  have ht : s * Real.exp d = t := by
    have h : Real.exp d * Real.exp (Real.log s) = Real.exp (Real.log t) := by
      rw [← Real.exp_add]
      congr 1
      rw [hd]; ring
    rw [Real.exp_log hs0, Real.exp_log ht0] at h
    rw [mul_comm]
    exact h
  have he : (1 + d / 2) ^ 2 ≤ Real.exp d := by
    have h1 : d / 2 + 1 ≤ Real.exp (d / 2) := Real.add_one_le_exp _
    have h2 : Real.exp d = Real.exp (d / 2) * Real.exp (d / 2) := by
      rw [← Real.exp_add, add_halves]
    rw [h2]
    have h3 := mul_le_mul h1 h1 (by linarith) (Real.exp_pos _).le
    nlinarith [h3]
  have hab : a + d ≤ a * (1 + d / 2) := by
    nlinarith [mul_nonneg hd0 (by linarith : (0:ℝ) ≤ a - 2)]
  have h0 : 0 ≤ a + d := by linarith
  have h3 : (a + d) ^ 2 ≤ (a * (1 + d / 2)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (add_nonneg h0 (le_trans h0 hab))]
  have h4 : a ^ 2 * (1 + d / 2) ^ 2 ≤ a ^ 2 * Real.exp d :=
    mul_le_mul_of_nonneg_left he (sq_nonneg a)
  have hsq : (a + d) ^ 2 ≤ a ^ 2 * Real.exp d := by nlinarith [h3, h4]
  rw [hb, ← ha, ← ht]
  nlinarith [mul_le_mul_of_nonneg_left hsq hs0.le]

/-- Squared subadditivity of w on [1, ∞). -/
theorem sq_subadd {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (w (r + s)) ^ 2 ≤ (w r) ^ 2 + (w s) ^ 2 := by
  rw [w_of_one_le hr, w_of_one_le hs, w_of_one_le (by linarith : (1:ℝ) ≤ r + s)]
  have h1 := ratio_antitone hr (by linarith : r ≤ r + s)
  have h2 := ratio_antitone hs (by linarith : s ≤ r + s)
  have ht : 0 < r + s := by linarith
  have key : (r + s) * (2 + Real.log (r + s)) ^ 2 ≤
      (r + s) * ((2 + Real.log r) ^ 2 + (2 + Real.log s) ^ 2) := by
    nlinarith [h1, h2]
  exact le_of_mul_le_mul_left key ht

/-- Squared subadditivity on positive integers. -/
theorem sq_subadd_nat (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (w ((r + s : ℕ) : ℝ)) ^ 2 ≤ (w (r : ℝ)) ^ 2 + (w (s : ℝ)) ^ 2 := by
  push_cast
  exact sq_subadd (by exact_mod_cast hr) (by exact_mod_cast hs)

theorem w_nat_mono {m n : ℕ} (h : m ≤ n) : w (m : ℝ) ≤ w (n : ℝ) :=
  w_mono (Nat.cast_nonneg m) (by exact_mod_cast h)

/-- An integer-valued metric. -/
structure NatMetric (α : Type*) where
  d : α → α → ℕ
  eq_zero_iff : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

variable {α : Type*}

/-- The squared transformed distance D = (w ∘ d)^2. -/
noncomputable def sqDist (M : NatMetric α) (x y : α) : ℝ := (w (M.d x y : ℝ)) ^ 2

theorem sqDist_nonneg (M : NatMetric α) (x y : α) : 0 ≤ sqDist M x y := by
  unfold sqDist
  exact sq_nonneg _

theorem sqDist_self (M : NatMetric α) (x : α) : sqDist M x x = 0 := by
  unfold sqDist
  rw [(M.eq_zero_iff x x).2 rfl, Nat.cast_zero, w_zero]
  norm_num

theorem sqDist_eq_zero_iff (M : NatMetric α) (x y : α) : sqDist M x y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold sqDist at h
    by_contra hne
    have hd : M.d x y ≠ 0 := fun h0 => hne ((M.eq_zero_iff x y).1 h0)
    have hc : ((M.d x y : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
    have := w_ge_two hc
    nlinarith
  · rintro rfl
    exact sqDist_self M x

theorem sqDist_symm (M : NatMetric α) (x y : α) : sqDist M x y = sqDist M y x := by
  unfold sqDist
  rw [M.symm]

/-- Triangle inequality for the squared transformed distance. -/
theorem sqDist_triangle (M : NatMetric α) (x y z : α) :
    sqDist M x z ≤ sqDist M x y + sqDist M y z := by
  unfold sqDist
  by_cases hxy : x = y
  · rw [← hxy, (M.eq_zero_iff x x).2 rfl, Nat.cast_zero, w_zero]
    norm_num
  · by_cases hyz : y = z
    · rw [← hyz, (M.eq_zero_iff y y).2 rfl, Nat.cast_zero, w_zero]
      norm_num
    · have ha : 1 ≤ M.d x y :=
        Nat.one_le_iff_ne_zero.2 (fun h => hxy ((M.eq_zero_iff x y).1 h))
      have hb : 1 ≤ M.d y z :=
        Nat.one_le_iff_ne_zero.2 (fun h => hyz ((M.eq_zero_iff y z).1 h))
      have hmono := w_nat_mono (M.triangle x y z)
      have hsub := sq_subadd_nat _ _ ha hb
      have h0 := w_nonneg ((M.d x z : ℕ) : ℝ)
      have hstep : (w (M.d x z : ℝ)) ^ 2 ≤ (w ((M.d x y + M.d y z : ℕ) : ℝ)) ^ 2 := by
        nlinarith [mul_le_mul hmono hmono h0 (le_trans h0 hmono)]
      exact le_trans hstep hsub

/-- Main result: the squared transformed distance is a metric. -/
theorem sqDist_isMetric (M : NatMetric α) :
    (∀ x, sqDist M x x = 0) ∧
    (∀ x y, sqDist M x y = 0 ↔ x = y) ∧
    (∀ x y, sqDist M x y = sqDist M y x) ∧
    (∀ x y z, sqDist M x z ≤ sqDist M x y + sqDist M y z) :=
  ⟨sqDist_self M, sqDist_eq_zero_iff M, sqDist_symm M, sqDist_triangle M⟩

/-- Path inequality: D(x_0, x_n) ≤ Σ_{j<n} D(x_j, x_{j+1}). -/
theorem sqDist_path (M : NatMetric α) (x : ℕ → α) (n : ℕ) :
    sqDist M (x 0) (x n) ≤ ∑ j ∈ Finset.range n, sqDist M (x j) (x (j + 1)) := by
  induction n with
  | zero =>
    rw [sqDist_self]
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [sqDist_triangle M (x 0) (x k) (x (k + 1))]

/-- Maximal path inequality: for every j ≤ n,
    D(x_0, x_j) ≤ Σ_{i<n} D(x_i, x_{i+1}). -/
theorem sqDist_path_max (M : NatMetric α) (x : ℕ → α) (n j : ℕ) (hj : j ≤ n) :
    sqDist M (x 0) (x j) ≤ ∑ i ∈ Finset.range n, sqDist M (x i) (x (i + 1)) := by
  have h1 := sqDist_path M x j
  have h2 : ∑ i ∈ Finset.range j, sqDist M (x i) (x (i + 1)) ≤
      ∑ i ∈ Finset.range n, sqDist M (x i) (x (i + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
      (fun i _ _ => sqDist_nonneg M _ _)
  exact le_trans h1 h2

end MQSquaredNilsson

#print axioms MQSquaredNilsson.w_log_lip
#print axioms MQSquaredNilsson.w_mono
#print axioms MQSquaredNilsson.ratio_antitone
#print axioms MQSquaredNilsson.sq_subadd
#print axioms MQSquaredNilsson.sq_subadd_nat
#print axioms MQSquaredNilsson.sqDist_triangle
#print axioms MQSquaredNilsson.sqDist_isMetric
#print axioms MQSquaredNilsson.sqDist_path
#print axioms MQSquaredNilsson.sqDist_path_max
