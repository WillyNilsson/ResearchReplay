import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# QBinaryTV

Binomial weights `binw n p j = C(n,j) p^j (1-p)^(n-j)`. For `0 < p < q < 1`:
* normalization via the binomial theorem;
* monotone likelihood ratio: the sign of `P_j - Q_j` changes at most once, from `+` to `-`;
* a lower cumulative threshold `k` gives `∑_{j<k} (P_j - Q_j) = ½ ∑_j |P_j - Q_j|`;
* for any real weights `R` with total mass one and cumulative masses never exceeding
  those of `Q`, `½‖P - R‖₁ ≥ ½‖P - Q‖₁`.
All sums are finite real sums over `range (n+1)`.
-/

namespace QBinaryTV

open Finset

/-- Actual binomial weight. -/
noncomputable def binw (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- Normalization via the binomial theorem. -/
theorem binw_sum (n : ℕ) (p : ℝ) : ∑ j ∈ range (n + 1), binw n p j = 1 := by
  calc ∑ j ∈ range (n + 1), binw n p j
      = ∑ j ∈ range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold binw
        ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]

theorem my_pow_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ s : ℕ, x ^ s ≤ y ^ s
  | 0 => by simp
  | s + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_mul (my_pow_le hx hxy s) hxy hx
      (le_trans (pow_nonneg hx s) (my_pow_le hx hxy s))

theorem my_pow_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (s : ℕ) :
    x ^ (s + 1) < y ^ (s + 1) := by
  rw [pow_succ, pow_succ]
  have hA := my_pow_le hx hxy.le s
  have hB : 0 < y ^ s := pow_pos (lt_of_le_of_lt hx hxy) s
  nlinarith [mul_pos hB (sub_pos.mpr hxy), mul_nonneg hx (sub_nonneg.mpr hA)]

/-- Monotone likelihood ratio core: if `Q_j ≤ P_j` and `i < j ≤ n`, then `Q_i < P_i`. -/
theorem core {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) {n i j : ℕ}
    (hij : i < j) (hjn : j ≤ n) (h : binw n q j ≤ binw n p j) :
    binw n q i < binw n p i := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have ha : 0 < 1 - p := by linarith
  have hb : 0 < 1 - q := by linarith
  have hba : 1 - q < 1 - p := by linarith
  have hCi : (0 : ℝ) < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : i ≤ n)
  have hCj : (0 : ℝ) < (n.choose (i + s + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hjn
  unfold binw at h ⊢
  set m := n - (i + s + 1) with hm
  rw [show n - i = m + (s + 1) by omega]
  have h1 : q ^ (i + s + 1) * (1 - q) ^ m ≤ p ^ (i + s + 1) * (1 - p) ^ m := by
    rw [mul_assoc, mul_assoc] at h
    exact le_of_mul_le_mul_left h hCj
  have h1' : (q ^ i * (1 - q) ^ m) * q ^ (s + 1) ≤ (p ^ i * (1 - p) ^ m) * p ^ (s + 1) := by
    calc (q ^ i * (1 - q) ^ m) * q ^ (s + 1) = q ^ (i + s + 1) * (1 - q) ^ m := by ring
      _ ≤ p ^ (i + s + 1) * (1 - p) ^ m := h1
      _ = (p ^ i * (1 - p) ^ m) * p ^ (s + 1) := by ring
  have hu : 0 < p ^ i * (1 - p) ^ m := mul_pos (pow_pos hp i) (pow_pos ha m)
  have hps : p ^ (s + 1) ≤ q ^ (s + 1) := my_pow_le hp.le hpq.le _
  have hqs : 0 < q ^ (s + 1) := pow_pos (by linarith) _
  have hbs : (1 - q) ^ (s + 1) < (1 - p) ^ (s + 1) := my_pow_lt hb.le hba s
  have hvu : q ^ i * (1 - q) ^ m ≤ p ^ i * (1 - p) ^ m := by
    have : (q ^ i * (1 - q) ^ m) * q ^ (s + 1) ≤ (p ^ i * (1 - p) ^ m) * q ^ (s + 1) :=
      le_trans h1' (mul_le_mul_of_nonneg_left hps hu.le)
    exact le_of_mul_le_mul_right this hqs
  have key : q ^ i * (1 - q) ^ m * (1 - q) ^ (s + 1)
      < p ^ i * (1 - p) ^ m * (1 - p) ^ (s + 1) := by
    calc q ^ i * (1 - q) ^ m * (1 - q) ^ (s + 1)
        ≤ p ^ i * (1 - p) ^ m * (1 - q) ^ (s + 1) :=
          mul_le_mul_of_nonneg_right hvu (pow_pos hb _).le
      _ < p ^ i * (1 - p) ^ m * (1 - p) ^ (s + 1) := mul_lt_mul_of_pos_left hbs hu
  calc (n.choose i : ℝ) * q ^ i * (1 - q) ^ (m + (s + 1))
      = (n.choose i : ℝ) * (q ^ i * (1 - q) ^ m * (1 - q) ^ (s + 1)) := by ring
    _ < (n.choose i : ℝ) * (p ^ i * (1 - p) ^ m * (1 - p) ^ (s + 1)) :=
        mul_lt_mul_of_pos_left key hCi
    _ = (n.choose i : ℝ) * p ^ i * (1 - p) ^ (m + (s + 1)) := by ring

/-- Sign of `P_j - Q_j` is downward closed in `j` when positive. -/
theorem sign_change {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) {n i j : ℕ}
    (hij : i ≤ j) (hjn : j ≤ n) (h : binw n q j < binw n p j) :
    binw n q i < binw n p i := by
  rcases lt_or_eq_of_le hij with h' | h'
  · exact core hp hpq hq h' hjn h.le
  · subst h'
    exact h

/-- Single sign change from `+` to `-`: a threshold `k` exists. -/
theorem threshold_exists {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) (n : ℕ) :
    ∃ k, k ≤ n + 1 ∧ ∀ j, j ≤ n →
      (j < k → binw n q j < binw n p j) ∧ (k ≤ j → binw n p j ≤ binw n q j) := by
  classical
  have hex : ∃ k, ∀ j, k ≤ j → j ≤ n → binw n p j ≤ binw n q j :=
    ⟨n + 1, fun j h1 h2 => by omega⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (fun j h1 h2 => by omega),
    fun j hj => ⟨fun hjk => ?_, fun hkj => Nat.find_spec hex j hkj hj⟩⟩
  have hk0 : Nat.find hex - 1 < Nat.find hex := by omega
  have hfail := Nat.find_min hex hk0
  push_neg at hfail
  obtain ⟨j', hj'1, hj'2, hj'3⟩ := hfail
  exact sign_change hp hpq hq (by omega) hj'2 hj'3

/-- Optimal lower cumulative threshold attains half the ℓ₁ distance. -/
theorem threshold_eq_half_l1 {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) (n : ℕ) :
    ∃ k, k ≤ n + 1 ∧ ∑ j ∈ range k, (binw n p j - binw n q j)
      = (1 / 2) * ∑ j ∈ range (n + 1), |binw n p j - binw n q j| := by
  obtain ⟨k, hk, hsign⟩ := threshold_exists hp hpq hq n
  refine ⟨k, hk, ?_⟩
  have hsum0 : ∑ j ∈ range (n + 1), (binw n p j - binw n q j) = 0 := by
    rw [Finset.sum_sub_distrib, binw_sum, binw_sum, sub_self]
  have hA : ∑ j ∈ range k, |binw n p j - binw n q j|
      = ∑ j ∈ range k, (binw n p j - binw n q j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact abs_of_nonneg (sub_nonneg.mpr ((hsign j (by omega)).1 hj').le)
  have hB : ∑ j ∈ Ico k (n + 1), |binw n p j - binw n q j|
      = - ∑ j ∈ Ico k (n + 1), (binw n p j - binw n q j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    exact abs_of_nonpos (sub_nonpos.mpr ((hsign j (by omega)).2 hj'.1))
  have h1 : ∑ j ∈ range k, (binw n p j - binw n q j)
      + ∑ j ∈ Ico k (n + 1), (binw n p j - binw n q j)
      = ∑ j ∈ range (n + 1), (binw n p j - binw n q j) :=
    Finset.sum_range_add_sum_Ico _ hk
  have h2 : ∑ j ∈ range k, |binw n p j - binw n q j|
      + ∑ j ∈ Ico k (n + 1), |binw n p j - binw n q j|
      = ∑ j ∈ range (n + 1), |binw n p j - binw n q j| :=
    Finset.sum_range_add_sum_Ico _ hk
  linarith

/-- One-sided simulator bound: if `R` has total mass one and its cumulative masses never
exceed those of `Bin(n,q)`, then `TV(P,R) ≥ TV(P,Q)` (TV = half ℓ₁). -/
theorem tv_lower {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) (n : ℕ)
    (R : ℕ → ℝ) (hR : ∑ j ∈ range (n + 1), R j = 1)
    (hcum : ∀ k, k ≤ n + 1 → ∑ j ∈ range k, R j ≤ ∑ j ∈ range k, binw n q j) :
    (1 / 2) * ∑ j ∈ range (n + 1), |binw n p j - binw n q j|
      ≤ (1 / 2) * ∑ j ∈ range (n + 1), |binw n p j - R j| := by
  obtain ⟨k, hk, hkeq⟩ := threshold_eq_half_l1 hp hpq hq n
  have hc := hcum k hk
  have hstep : ∑ j ∈ range k, (binw n p j - binw n q j)
      ≤ ∑ j ∈ range k, (binw n p j - R j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  have h0 : ∑ j ∈ range (n + 1), (binw n p j - R j) = 0 := by
    rw [Finset.sum_sub_distrib, binw_sum, hR, sub_self]
  have h1 : ∑ j ∈ range k, (binw n p j - R j) + ∑ j ∈ Ico k (n + 1), (binw n p j - R j)
      = ∑ j ∈ range (n + 1), (binw n p j - R j) :=
    Finset.sum_range_add_sum_Ico _ hk
  have h2 : ∑ j ∈ range k, |binw n p j - R j| + ∑ j ∈ Ico k (n + 1), |binw n p j - R j|
      = ∑ j ∈ range (n + 1), |binw n p j - R j| :=
    Finset.sum_range_add_sum_Ico _ hk
  have hA : ∑ j ∈ range k, (binw n p j - R j) ≤ ∑ j ∈ range k, |binw n p j - R j| :=
    Finset.sum_le_sum (fun j _ => le_abs_self _)
  have hB : - ∑ j ∈ Ico k (n + 1), (binw n p j - R j)
      ≤ ∑ j ∈ Ico k (n + 1), |binw n p j - R j| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun j _ => neg_le_abs _)
  linarith

end QBinaryTV

-- Scope: binomial normalization (binomial theorem).
#print axioms QBinaryTV.binw_sum
-- Scope: monotone likelihood ratio, sign change at most once from + to −.
#print axioms QBinaryTV.core
#print axioms QBinaryTV.threshold_exists
-- Scope: lower cumulative threshold equals half the ℓ₁ distance.
#print axioms QBinaryTV.threshold_eq_half_l1
-- Scope: one-sided simulator lower bound on TV(P,R).
#print axioms QBinaryTV.tv_lower
