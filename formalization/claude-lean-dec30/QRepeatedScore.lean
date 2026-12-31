import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Module QRepeatedScore.

Finite part of the sharp exponential bound in the repetition theorem.
For finite p.m.f.s `P`, `Q` on a finset `s` and positive weights `z`,
`(1 - TV(P,Q))^2 ≤ (∑ P_i / z_i) * (∑ Q_i * z_i)`.
Given the two moment bounds at `t = √(p(1-q)/(q(1-p)))` with `0 < q < p < 1`,
we get `(1 - TV(P,Q))^2 ≤ (1 - (p-q)^2)^n`.
No independence assumption on `Q` is used. Only the two moment bounds enter.
-/

namespace QRepeatedScore

open Finset

/-- Total variation distance of two finitely supported functions on `s`. -/
noncomputable def TV {ι : Type*} (s : Finset ι) (P Q : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i ∈ s, |P i - Q i|

lemma pow_le_pow_of_le {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_mul (pow_le_pow_of_le h0 h n) h h0 (pow_nonneg (h0.trans h) n)

lemma one_sub_tv {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hPs : ∑ i ∈ s, P i = 1) (hQs : ∑ i ∈ s, Q i = 1) :
    1 - TV s P Q = ∑ i ∈ s, min (P i) (Q i) := by
  unfold TV
  have h : ∀ i, min (P i) (Q i) = (P i + Q i - |P i - Q i|) * (1 / 2) := by
    intro i
    rcases le_total (P i) (Q i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hPs, hQs]
  ring

/-- Scope: weighted Cauchy bound `(1-TV)^2 ≤ (∑ P/z)(∑ Q z)` for arbitrary finite p.m.f.s
and positive weights. -/
theorem weighted_cauchy {ι : Type*} (s : Finset ι) (P Q z : ι → ℝ)
    (hP0 : ∀ i ∈ s, 0 ≤ P i) (hQ0 : ∀ i ∈ s, 0 ≤ Q i)
    (hPs : ∑ i ∈ s, P i = 1) (hQs : ∑ i ∈ s, Q i = 1)
    (hz : ∀ i ∈ s, 0 < z i) :
    (1 - TV s P Q) ^ 2 ≤ (∑ i ∈ s, P i / z i) * (∑ i ∈ s, Q i * z i) := by
  rw [one_sub_tv s P Q hPs hQs]
  have hle : ∑ i ∈ s, min (P i) (Q i)
      ≤ ∑ i ∈ s, Real.sqrt (P i / z i) * Real.sqrt (Q i * z i) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← Real.sqrt_mul (div_nonneg (hP0 i hi) (hz i hi).le)]
    have hzne : z i ≠ 0 := (hz i hi).ne'
    have heq : P i / z i * (Q i * z i) = P i * Q i := by
      calc P i / z i * (Q i * z i) = P i * Q i * (z i / z i) := by ring
        _ = P i * Q i := by rw [div_self hzne, mul_one]
    rw [heq]
    have h0 : 0 ≤ min (P i) (Q i) := le_min (hP0 i hi) (hQ0 i hi)
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    calc min (P i) (Q i) ^ 2 = min (P i) (Q i) * min (P i) (Q i) := sq _
      _ ≤ P i * Q i := mul_le_mul (min_le_left _ _) (min_le_right _ _) h0 (hP0 i hi)
  have hnn : 0 ≤ ∑ i ∈ s, min (P i) (Q i) :=
    Finset.sum_nonneg (fun i hi => le_min (hP0 i hi) (hQ0 i hi))
  calc (∑ i ∈ s, min (P i) (Q i)) ^ 2
      ≤ (∑ i ∈ s, Real.sqrt (P i / z i) * Real.sqrt (Q i * z i)) ^ 2 :=
        pow_le_pow_of_le hnn hle 2
    _ ≤ (∑ i ∈ s, Real.sqrt (P i / z i) ^ 2) * (∑ i ∈ s, Real.sqrt (Q i * z i) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ = (∑ i ∈ s, P i / z i) * (∑ i ∈ s, Q i * z i) := by
        congr 1
        · exact Finset.sum_congr rfl
            (fun i hi => Real.sq_sqrt (div_nonneg (hP0 i hi) (hz i hi).le))
        · exact Finset.sum_congr rfl
            (fun i hi => Real.sq_sqrt (mul_nonneg (hQ0 i hi) (hz i hi).le))

/-- `t > 1` for `0 < q < p < 1`. -/
theorem t_gt_one {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    1 < Real.sqrt (p * (1 - q) / (q * (1 - p))) := by
  have hden : 0 < q * (1 - p) := mul_pos hq (by linarith)
  have hX : 1 < p * (1 - q) / (q * (1 - p)) := by
    rw [one_lt_div hden]; nlinarith
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < _ := Real.sqrt_lt_sqrt (by norm_num) hX

lemma t_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1q : 0 < 1 - q) :
    Real.sqrt (p * (1 - q) / (q * (1 - p)))
      = (Real.sqrt p * Real.sqrt (1 - q)) / (Real.sqrt q * Real.sqrt (1 - p)) := by
  rw [Real.sqrt_div (mul_nonneg hp.le h1q.le), Real.sqrt_mul hp.le, Real.sqrt_mul hq.le]

/-- Exact identity: the product of the two bases at `t` is `(√(pq) + √((1-p)(1-q)))^2`. -/
theorem base_identity {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    (1 - p + p / Real.sqrt (p * (1 - q) / (q * (1 - p))))
      * (1 - q + q * Real.sqrt (p * (1 - q) / (q * (1 - p))))
      = (Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q))) ^ 2 := by
  have hp : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  rw [t_eq hp hq h1q, Real.sqrt_mul hp.le q, Real.sqrt_mul h1p.le (1 - q)]
  have key : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
      (b ^ 2 + a ^ 2 / (a * d / (c * b))) * (d ^ 2 + c ^ 2 * (a * d / (c * b)))
        = (a * c + b * d) ^ 2 := by
    intro a b c d ha hb hc hd
    have ha' := ha.ne'
    have hb' := hb.ne'
    have hc' := hc.ne'
    have hd' := hd.ne'
    field_simp <;> ring
  have := key (Real.sqrt p) (Real.sqrt (1 - p)) (Real.sqrt q) (Real.sqrt (1 - q))
    (Real.sqrt_pos.2 hp) (Real.sqrt_pos.2 h1p) (Real.sqrt_pos.2 hq) (Real.sqrt_pos.2 h1q)
  rw [Real.sq_sqrt hp.le, Real.sq_sqrt h1p.le, Real.sq_sqrt hq.le,
    Real.sq_sqrt h1q.le] at this
  exact this

/-- Exact identity: squared base plus `(p-q)^2` equals `1 - (√(p(1-p)) - √(q(1-q)))^2`. -/
theorem squared_base_identity {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp1 : p ≤ 1)
    (hq1 : q ≤ 1) :
    (Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q))) ^ 2 + (p - q) ^ 2
      = 1 - (Real.sqrt (p * (1 - p)) - Real.sqrt (q * (1 - q))) ^ 2 := by
  have h1p : 0 ≤ 1 - p := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  rw [Real.sqrt_mul hp q, Real.sqrt_mul h1p (1 - q), Real.sqrt_mul hp (1 - p),
    Real.sqrt_mul hq (1 - q)]
  have key2 : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 →
      (a * c + b * d) ^ 2 + (a ^ 2 - c ^ 2) ^ 2 = 1 - (a * b - c * d) ^ 2 := by
    intro a b c d h1 h2
    linear_combination (a ^ 2 + d ^ 2) * h1 + (1 - a ^ 2 + c ^ 2) * h2
  have := key2 (Real.sqrt p) (Real.sqrt (1 - p)) (Real.sqrt q) (Real.sqrt (1 - q))
    (by rw [Real.sq_sqrt hp, Real.sq_sqrt h1p]; ring)
    (by rw [Real.sq_sqrt hq, Real.sq_sqrt h1q]; ring)
  rw [Real.sq_sqrt hp, Real.sq_sqrt hq] at this
  exact this

/-- Scope: from the two moment bounds (at the optimal `t`) and the weighted Cauchy bound,
`(1 - TV(P,Q))^2 ≤ (1 - (p-q)^2)^n`, for `0 < q < p < 1`, arbitrary finite p.m.f.s
`P`, `Q` and positive weights `z`. No independence of `Q` is assumed. -/
theorem repeated_score_bound {ι : Type*} (s : Finset ι) (P Q z : ι → ℝ)
    (hP0 : ∀ i ∈ s, 0 ≤ P i) (hQ0 : ∀ i ∈ s, 0 ≤ Q i)
    (hPs : ∑ i ∈ s, P i = 1) (hQs : ∑ i ∈ s, Q i = 1)
    (hz : ∀ i ∈ s, 0 < z i) (n : ℕ) {p q : ℝ}
    (hq : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hPm : ∑ i ∈ s, P i / z i
      ≤ (1 - p + p / Real.sqrt (p * (1 - q) / (q * (1 - p)))) ^ n)
    (hQm : ∑ i ∈ s, Q i * z i
      ≤ (1 - q + q * Real.sqrt (p * (1 - q) / (q * (1 - p)))) ^ n) :
    (1 - TV s P Q) ^ 2 ≤ (1 - (p - q) ^ 2) ^ n := by
  have hp : 0 < p := by linarith
  have ht := t_gt_one hq hqp hp1
  have htpos : 0 < Real.sqrt (p * (1 - q) / (q * (1 - p))) := by linarith
  have hA : 0 < 1 - p + p / Real.sqrt (p * (1 - q) / (q * (1 - p))) := by
    have := div_pos hp htpos; linarith
  have hB : 0 < 1 - q + q * Real.sqrt (p * (1 - q) / (q * (1 - p))) := by
    have := mul_pos hq htpos; linarith
  have hle : (1 - p + p / Real.sqrt (p * (1 - q) / (q * (1 - p))))
      * (1 - q + q * Real.sqrt (p * (1 - q) / (q * (1 - p)))) ≤ 1 - (p - q) ^ 2 := by
    rw [base_identity hq hqp hp1]
    have := squared_base_identity hp.le hq.le hp1.le (by linarith : q ≤ 1)
    nlinarith [sq_nonneg (Real.sqrt (p * (1 - p)) - Real.sqrt (q * (1 - q)))]
  have hPnn : 0 ≤ ∑ i ∈ s, P i / z i :=
    Finset.sum_nonneg (fun i hi => div_nonneg (hP0 i hi) (hz i hi).le)
  calc (1 - TV s P Q) ^ 2 ≤ (∑ i ∈ s, P i / z i) * (∑ i ∈ s, Q i * z i) :=
        weighted_cauchy s P Q z hP0 hQ0 hPs hQs hz
    _ ≤ (1 - p + p / Real.sqrt (p * (1 - q) / (q * (1 - p)))) ^ n
          * (1 - q + q * Real.sqrt (p * (1 - q) / (q * (1 - p)))) ^ n :=
        mul_le_mul hPm hQm (Finset.sum_nonneg
          (fun i hi => mul_nonneg (hQ0 i hi) (hz i hi).le)) (pow_nonneg hA.le n)
    _ = ((1 - p + p / Real.sqrt (p * (1 - q) / (q * (1 - p))))
          * (1 - q + q * Real.sqrt (p * (1 - q) / (q * (1 - p))))) ^ n :=
        (mul_pow _ _ _).symm
    _ ≤ (1 - (p - q) ^ 2) ^ n := pow_le_pow_of_le (mul_pos hA hB).le hle n

end QRepeatedScore

#print axioms QRepeatedScore.weighted_cauchy
#print axioms QRepeatedScore.t_gt_one
#print axioms QRepeatedScore.base_identity
#print axioms QRepeatedScore.squared_base_identity
#print axioms QRepeatedScore.repeated_score_bound
