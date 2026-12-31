import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# WittDiscrete

A discrete replacement for the derivative argument at the end of the
divergent case. The sequences `p, q, w` model `|p(z_i)|`, `|q(z_i)|` and the
remaining part of the squared length of a shortest vector at time `t + iL`.
`m i` is the minimal squared length.

* `hratio` is the growth of `q/p`. It is the exponential of
  `R(t+L) ≥ R(t) + 2L - 2 log C`.
* `htrans` says that the next minimizer, transported back by `g_{-L}`, is
  no shorter than the current minimum.

No differential hypotheses are used.
-/

namespace WittDiscrete

/-- Bernoulli-type growth of the ratio `q/p`. -/
theorem ratio_growth (τ : ℝ) (hτ : 0 < τ) (p q : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hratio : ∀ i, (1 + τ) * (q i / p i) ≤ q (i + 1) / p (i + 1)) :
    ∀ n : ℕ, (1 + (n : ℝ) * τ) * (q 0 / p 0) ≤ q n / p n := by
  have hr0 : 0 < q 0 / p 0 := div_pos (hq 0) (hp 0)
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 := hratio k
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0:ℝ) ≤ 1 + τ)
    have h3 : 0 ≤ (k : ℝ) * τ * τ * (q 0 / p 0) := by
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      exact mul_nonneg (mul_nonneg (mul_nonneg this hτ.le) hτ.le) hr0.le
    push_cast
    nlinarith [h1, h2, h3]

/-- Scope: the main discrete lemma. Under ratio growth by `1+τ` and backward
transport with stretch `E > 1`, the minimal squared lengths `m i` are
eventually nondecreasing. -/
theorem eventually_mono (E τ : ℝ) (hE : 1 < E) (hτ : 0 < τ)
    (p q w m : ℕ → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, m i = p i ^ 2 + q i ^ 2 + w i)
    (hratio : ∀ i, (1 + τ) * (q i / p i) ≤ q (i + 1) / p (i + 1))
    (htrans : ∀ i, m i ≤ E ^ 2 * p (i + 1) ^ 2 + q (i + 1) ^ 2 / E ^ 2 + w (i + 1)) :
    ∃ N : ℕ, ∀ i, N ≤ i → m i ≤ m (i + 1) := by
  have hr0 : 0 < q 0 / p 0 := div_pos (hq 0) (hp 0)
  have hgrow := ratio_growth τ hτ p q hp hq hratio
  obtain ⟨N, hN⟩ := exists_nat_gt (E / (τ * (q 0 / p 0)))
  have htr : 0 < τ * (q 0 / p 0) := mul_pos hτ hr0
  have hNE : E < (N : ℝ) * (τ * (q 0 / p 0)) := by
    have h := mul_lt_mul_of_pos_right hN htr
    have hne : τ * (q 0 / p 0) ≠ 0 := ne_of_gt htr
    have : E / (τ * (q 0 / p 0)) * (τ * (q 0 / p 0)) = E := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
    linarith
  refine ⟨N, fun i hi => ?_⟩
  have hi' : (N : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ i + 1)
  have hg := hgrow (i + 1)
  have h4 := mul_le_mul_of_nonneg_right hi' htr.le
  have hrat : E ≤ q (i + 1) / p (i + 1) := by nlinarith [hg, h4, hNE, hr0]
  have ha := hp (i + 1)
  have hb := hq (i + 1)
  have hEa : E * p (i + 1) ≤ q (i + 1) := by
    have hne : p (i + 1) ≠ 0 := ne_of_gt ha
    have h5 : q (i + 1) / p (i + 1) * p (i + 1) = q (i + 1) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
    have h6 := mul_le_mul_of_nonneg_right hrat ha.le
    linarith
  have hsq : (E * p (i + 1)) ^ 2 ≤ q (i + 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hEa)
      (add_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ E) ha.le) hb.le)]
  have hE2 : 0 < E ^ 2 := pow_pos (by linarith) 2
  have hE2ne : E ^ 2 ≠ 0 := ne_of_gt hE2
  have hc : q (i + 1) ^ 2 = E ^ 2 * (q (i + 1) ^ 2 / E ^ 2) := by
    have h9 : E ^ 2 * (q (i + 1) ^ 2 / E ^ 2) = q (i + 1) ^ 2 := by
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hE2ne, mul_one]
    exact h9.symm
  have hac : p (i + 1) ^ 2 ≤ q (i + 1) ^ 2 / E ^ 2 := by
    have : E ^ 2 * p (i + 1) ^ 2 ≤ E ^ 2 * (q (i + 1) ^ 2 / E ^ 2) := by
      rw [← hc]; nlinarith [hsq]
    exact le_of_mul_le_mul_left this hE2
  have hE21 : 0 ≤ E ^ 2 - 1 := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left hac hE21
  have h8 := htrans i
  rw [hm (i + 1)]
  nlinarith [h7, h8, hc]

/-- Scope: consequence. The positive `m i` are eventually bounded below by a
positive constant, so they cannot tend to zero. -/
theorem not_tendsto_zero (E τ : ℝ) (hE : 1 < E) (hτ : 0 < τ)
    (p q w m : ℕ → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, m i = p i ^ 2 + q i ^ 2 + w i)
    (hratio : ∀ i, (1 + τ) * (q i / p i) ≤ q (i + 1) / p (i + 1))
    (htrans : ∀ i, m i ≤ E ^ 2 * p (i + 1) ^ 2 + q (i + 1) ^ 2 / E ^ 2 + w (i + 1)) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ i, M ≤ i → m i < ε) := by
  obtain ⟨N, hmono⟩ := eventually_mono E τ hE hτ p q w m hp hq hw hm hratio htrans
  have hfromN : ∀ k : ℕ, m N ≤ m (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hmono (N + k) (by omega)
      show m N ≤ m (N + k + 1)
      linarith
  have hpos : 0 < m N := by
    rw [hm N]
    have := pow_pos (hp N) 2
    have := pow_pos (hq N) 2
    have := hw N
    linarith
  intro h
  obtain ⟨M, hM⟩ := h (m N) hpos
  have h1 := hM (N + M) (by omega)
  have h2 := hfromN M
  linarith

/-- Scope: the growth hypothesis with `τ = E²/C² - 1`. It comes from
`E > C ≥ 1` and the ratio comparison with multiplier `E²/C²`, which is the
exponential form of `R(t+L) ≥ R(t) + 2L - 2 log C` with `E = e^L`. -/
theorem eventually_mono_of_C (E C : ℝ) (hC : 1 ≤ C) (hCE : C < E)
    (p q w m : ℕ → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, m i = p i ^ 2 + q i ^ 2 + w i)
    (hratio : ∀ i, (E ^ 2 / C ^ 2) * (q i / p i) ≤ q (i + 1) / p (i + 1))
    (htrans : ∀ i, m i ≤ E ^ 2 * p (i + 1) ^ 2 + q (i + 1) ^ 2 / E ^ 2 + w (i + 1)) :
    (∃ N : ℕ, ∀ i, N ≤ i → m i ≤ m (i + 1)) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ i, M ≤ i → m i < ε) := by
  have hE : 1 < E := by linarith
  have hC2 : 0 < C ^ 2 := pow_pos (by linarith) 2
  have hlt : C ^ 2 < E ^ 2 := by nlinarith
  have hτ : 0 < E ^ 2 / C ^ 2 - 1 := by
    have := (one_lt_div hC2).2 hlt
    linarith
  have hratio' : ∀ i, (1 + (E ^ 2 / C ^ 2 - 1)) * (q i / p i) ≤ q (i + 1) / p (i + 1) := by
    intro i
    have h := hratio i
    have he : 1 + (E ^ 2 / C ^ 2 - 1) = E ^ 2 / C ^ 2 := by ring
    rw [he]
    exact h
  exact ⟨eventually_mono E _ hE hτ p q w m hp hq hw hm hratio' htrans,
    not_tendsto_zero E _ hE hτ p q w m hp hq hw hm hratio' htrans⟩

end WittDiscrete

#print axioms WittDiscrete.eventually_mono
#print axioms WittDiscrete.not_tendsto_zero
#print axioms WittDiscrete.eventually_mono_of_C
