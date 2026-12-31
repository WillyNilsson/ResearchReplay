/-
MQCancellation: the extrapolation weights of Maurey, Section 4.

Main results:

* `MQCancellation.exists_cancelling_weights`. Every nonempty finite set `S` of real
  nodes has real weights `w` with `∑ w = 1` and `∑ w y * y^l = 0` for
  `1 ≤ l < card S`. The proof inducts on `S` and does not use Vandermonde
  determinants. When a node `x` is inserted, each old weight `w y` is multiplied
  by `x/(x-y)`. The weight at `x` is then chosen to restore normalization. The
  new moments satisfy `M (l+1) = x * M l - x * m l`, where `m` are the old
  moments. Since `M 0 = 1` and `m 0 = 1`, all moments of order `1..card S`
  vanish.

* `MQCancellation.cancellation_bound`. Suppose the nodes lie in `(0,1]`, for
  example the reciprocal nodes `1/j`. Then for every `0 ≤ t ≤ 1` and every
  exponent `l`, the combined eigenvalue `∑ w y (t y)^l` differs from the `R_0`
  eigenvalue by at most `(∑ |w y|) * t^(card S)`. The `R_0` eigenvalue is `1`
  if `l = 0` and `0` otherwise.

Missing bridge: these are scalar statements about the eigenvalues `(t/j)^l`.
Transferring them to operator norms on `L_2(T;E_m)` requires the orthogonal
degree decomposition of the masks, which is not formalized here. Reindexing the
reciprocal nodes `{1/j : 1 ≤ j ≤ r}` (card `r`) is also left implicit.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace MQCancellation

theorem pow_le_pow_of_base {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_mul (pow_le_pow_of_base ha hab n) hab ha
      (pow_nonneg (le_trans ha hab) n)

theorem pow_exp_antitone {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {r : ℕ} :
    ∀ k : ℕ, t ^ (r + k) ≤ t ^ r
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.add_assoc, pow_succ]
    have h := pow_exp_antitone h0 h1 (r := r) k
    nlinarith [mul_nonneg (pow_nonneg h0 (r + k)) (sub_nonneg.mpr h1)]

theorem exists_cancelling_weights (S : Finset ℝ) (hS : S.Nonempty) :
    ∃ w : ℝ → ℝ, ∑ y ∈ S, w y = 1 ∧
      ∀ l : ℕ, 1 ≤ l → l < S.card → ∑ y ∈ S, w y * y ^ l = 0 := by
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro h
    exact absurd h Finset.not_nonempty_empty
  · intro x S hx ih _
    by_cases hS : S = ∅
    · subst hS
      refine ⟨fun _ => 1, ?_, ?_⟩
      · simp
      · intro l h1 h2
        have hc : (insert x (∅ : Finset ℝ)).card = 1 := by simp
        omega
    · obtain ⟨w, hw0, hwl⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hS)
      obtain ⟨v, hvx, hvS⟩ : ∃ v : ℝ → ℝ,
          v x = 1 - ∑ y ∈ S, w y * x / (x - y) ∧
          ∀ y ∈ S, v y = w y * x / (x - y) :=
        ⟨fun z => if z = x then 1 - ∑ y ∈ S, w y * x / (x - y)
            else w z * x / (x - z),
          by simp,
          fun y hy => by
            have hne : y ≠ x := fun h => hx (by rw [← h]; exact hy)
            simp [hne]⟩
      have hvsumS : ∑ y ∈ S, v y = ∑ y ∈ S, w y * x / (x - y) :=
        Finset.sum_congr rfl hvS
      have hvsum : ∑ z ∈ insert x S, v z = 1 := by
        rw [Finset.sum_insert hx, hvx, hvsumS]
        ring
      have hrel : ∀ l : ℕ,
          ∑ y ∈ S, v y * y ^ l * (x - y) = x * ∑ y ∈ S, w y * y ^ l := by
        intro l
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        rw [hvS y hy]
        have hne : x - y ≠ 0 :=
          sub_ne_zero.mpr (fun h => hx (by rw [h]; exact hy))
        have e : w y * x / (x - y) * y ^ l * (x - y)
            = w y * x * y ^ l * ((x - y) * (x - y)⁻¹) := by
          rw [div_eq_mul_inv]; ring
        rw [e, mul_inv_cancel₀ hne]
        ring
      have hrec : ∀ l : ℕ,
          ∑ z ∈ insert x S, v z * z ^ (l + 1)
            = x * ∑ z ∈ insert x S, v z * z ^ l - x * ∑ y ∈ S, w y * y ^ l := by
        intro l
        rw [Finset.sum_insert hx, Finset.sum_insert hx, ← hrel l]
        have h2 : ∑ y ∈ S, v y * y ^ l * (x - y)
            = x * ∑ y ∈ S, v y * y ^ l - ∑ y ∈ S, v y * y ^ (l + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro y _
          ring
        rw [h2]
        ring
      have main : ∀ l : ℕ, 1 ≤ l → l < S.card + 1 →
          ∑ z ∈ insert x S, v z * z ^ l = 0 := by
        intro l
        induction l with
        | zero => intro h; omega
        | succ n ihn =>
          intro h1 h2
          rcases Nat.eq_zero_or_pos n with hn | hn
          · subst hn
            rw [hrec 0]
            simp only [pow_zero, mul_one]
            rw [hvsum, hw0]
            ring
          · rw [hrec n, ihn (by omega) (by omega), hwl n (by omega) (by omega)]
            ring
      refine ⟨v, hvsum, fun l h1 h2 => ?_⟩
      apply main l h1
      have := Finset.card_insert_le x S
      omega

theorem cancellation_bound (S : Finset ℝ) (w : ℝ → ℝ)
    (hpos : ∀ y ∈ S, 0 < y ∧ y ≤ 1)
    (hw0 : ∑ y ∈ S, w y = 1)
    (hwl : ∀ l : ℕ, 1 ≤ l → l < S.card → ∑ y ∈ S, w y * y ^ l = 0)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (l : ℕ) :
    |∑ y ∈ S, w y * (t * y) ^ l - (if l = 0 then 1 else 0)|
      ≤ (∑ y ∈ S, |w y|) * t ^ S.card := by
  have hnn : 0 ≤ (∑ y ∈ S, |w y|) * t ^ S.card :=
    mul_nonneg (Finset.sum_nonneg (fun y _ => abs_nonneg _)) (pow_nonneg h0 _)
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    rw [if_pos rfl]
    simp only [pow_zero, mul_one]
    rw [hw0, sub_self, abs_zero]
    exact hnn
  · rw [if_neg (by omega)]
    by_cases hlc : l < S.card
    · have e : ∑ y ∈ S, w y * (t * y) ^ l = t ^ l * ∑ y ∈ S, w y * y ^ l := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [mul_pow]
        ring
      rw [e, hwl l hl hlc, mul_zero, sub_zero, abs_zero]
      exact hnn
    · rw [sub_zero]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨hy0, hy1⟩ := hpos y hy
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hty0 : 0 ≤ t * y := mul_nonneg h0 hy0.le
      have hty : t * y ≤ t := by nlinarith
      rw [abs_of_nonneg (pow_nonneg hty0 l)]
      obtain ⟨k, hk⟩ : ∃ k, l = S.card + k := ⟨l - S.card, by omega⟩
      calc (t * y) ^ l ≤ t ^ l := pow_le_pow_of_base hty0 hty l
        _ ≤ t ^ S.card := by rw [hk]; exact pow_exp_antitone h0 h1 k

end MQCancellation

#print axioms MQCancellation.pow_le_pow_of_base
#print axioms MQCancellation.pow_exp_antitone
#print axioms MQCancellation.exists_cancelling_weights
#print axioms MQCancellation.cancellation_bound
