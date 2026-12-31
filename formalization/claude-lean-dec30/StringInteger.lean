import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace StringInteger

lemma one_le_two_pow' : ∀ n : ℕ, (1:ℤ) ≤ 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    rw [pow_succ]
    have := one_le_two_pow' n
    linarith

lemma two_le_two_pow' : ∀ n : ℕ, 1 ≤ n → (2:ℤ) ≤ 2 ^ n
  | 0, h => absurd h (by norm_num)
  | n + 1, _ => by
    rw [pow_succ]
    have := one_le_two_pow' n
    linarith

lemma pow_mono_base (x : ℤ) (hx : 2 ≤ x) : ∀ n : ℕ, (2:ℤ) ^ n ≤ x ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := pow_mono_base x hx n
    have h0 : (0:ℤ) ≤ 2 ^ n := pow_nonneg (by norm_num) n
    rw [pow_succ, pow_succ]
    nlinarith

lemma key_exp (n : ℕ) (hn : 3 ≤ n) : (3:ℤ) * n + 2 < 2 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm' : (3:ℤ) ≤ m := by exact_mod_cast hm
    push_cast
    rw [pow_succ]
    linarith

-- Scope: the full arithmetic lemma. For naturals a ≥ 2 and positive i, k,
-- (i+k)(-a)^i = k + i(-a)^(i+k) holds in ℤ iff (a,i,k) = (2,1,2).
theorem main (a i k : ℕ) (ha : 2 ≤ a) (hi : 0 < i) (hk : 0 < k) :
    (((i:ℤ) + k) * (-(a:ℤ)) ^ i = k + i * (-(a:ℤ)) ^ (i + k)) ↔
      (a = 2 ∧ i = 1 ∧ k = 2) := by
  constructor
  · intro h
    have haz : (2:ℤ) ≤ a := by exact_mod_cast ha
    have hA : (2:ℤ) ≤ (a:ℤ) ^ i :=
      le_trans (two_le_two_pow' i hi) (pow_mono_base _ haz i)
    have hB : (2:ℤ) ≤ (a:ℤ) ^ k :=
      le_trans (two_le_two_pow' k hk) (pow_mono_base _ haz k)
    have i0 : (0:ℤ) ≤ i := by exact_mod_cast Nat.zero_le i
    have hi' : (1:ℤ) ≤ i := by exact_mod_cast hi
    have hk' : (1:ℤ) ≤ k := by exact_mod_cast hk
    have hkA : (2:ℤ) * k ≤ k * (a:ℤ) ^ i := by nlinarith
    have hiAB : 0 ≤ (i:ℤ) * ((a:ℤ) ^ i * (a:ℤ) ^ k) := by
      apply mul_nonneg i0
      apply mul_nonneg <;> linarith
    have hiA : 0 ≤ (i:ℤ) * (a:ℤ) ^ i := mul_nonneg i0 (by linarith)
    have hmul : (a:ℤ) ^ i * (2 * i * ((a:ℤ) ^ k - 1)) ≤ (a:ℤ) ^ i * (3 * k) := by
      rw [pow_add] at h
      rcases Nat.even_or_odd i with hie | hio <;>
        rcases Nat.even_or_odd k with hke | hko
      · rw [hie.neg_pow, hke.neg_pow] at h
        nlinarith
      · rw [hie.neg_pow, hko.neg_pow] at h
        nlinarith
      · rw [hio.neg_pow, hke.neg_pow] at h
        nlinarith
      · rw [hio.neg_pow, hko.neg_pow] at h
        nlinarith
    have hkey : (2:ℤ) * i * ((a:ℤ) ^ k - 1) ≤ 3 * k :=
      le_of_mul_le_mul_left hmul (by linarith)
    have h2 : (2:ℤ) * ((a:ℤ) ^ k - 1) ≤ 3 * k := by
      nlinarith [mul_nonneg (show (0:ℤ) ≤ i - 1 by linarith)
        (show (0:ℤ) ≤ (a:ℤ) ^ k - 1 by linarith)]
    have hk2 : k ≤ 2 := by
      by_contra hc
      have h3 := key_exp k (by omega)
      have h4 := pow_mono_base _ haz k
      linarith
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exfalso
      push_cast at h2 hkey
      have ha2 : (2:ℤ) * a ≤ 5 := by nlinarith
      have ha3 : a = 2 := by
        have : 2 * a ≤ 5 := by exact_mod_cast ha2
        omega
      subst ha3
      push_cast at hkey
      have hi1 : i = 1 := by
        have : (2:ℤ) * i ≤ 3 := by nlinarith
        have : 2 * i ≤ 3 := by exact_mod_cast this
        omega
      subst hi1
      norm_num at h
    · push_cast at h2 hkey
      have ha2 : (a:ℤ) < 3 := by nlinarith
      have ha3 : a = 2 := by
        have : a < 3 := by exact_mod_cast ha2
        omega
      subst ha3
      push_cast at hkey
      have hi1 : i = 1 := by
        have : (i:ℤ) ≤ 1 := by nlinarith
        have : i ≤ 1 := by exact_mod_cast this
        omega
      exact ⟨rfl, hi1, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end StringInteger

#print axioms StringInteger.main
