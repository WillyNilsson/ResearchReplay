import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import StringInteger
import StringDenominators

namespace StringClassify

-- Scope: complete integer classification of missing links. For positive naturals
-- a, c, i, k with gcd(a,c) = 1, the identity
-- (i+k)(-a)^i c^k = k c^(i+k) + i(-a)^(i+k) holds in ℤ iff
-- (a = c = 1, i and k even) or (a,c,i,k) = (2,1,1,2) or (1,2,2,1).
theorem int_classify (a c i k : ℕ) (ha : 0 < a) (hc : 0 < c) (hi : 0 < i) (hk : 0 < k)
    (hac : Nat.Coprime a c) :
    (((i : ℤ) + k) * (-(a : ℤ)) ^ i * (c : ℤ) ^ k
        = (k : ℤ) * (c : ℤ) ^ (i + k) + (i : ℤ) * (-(a : ℤ)) ^ (i + k)) ↔
      ((a = 1 ∧ c = 1 ∧ Even i ∧ Even k) ∨ (a = 2 ∧ c = 1 ∧ i = 1 ∧ k = 2) ∨
        (a = 1 ∧ c = 2 ∧ i = 2 ∧ k = 1)) := by
  constructor
  · intro h
    have hi' : (0:ℤ) < i := by exact_mod_cast hi
    have hk' : (0:ℤ) < k := by exact_mod_cast hk
    obtain ⟨_, _, hor⟩ :=
      StringDenominators.string_zero_obstruction a c i k ha hc hi hk hac h
    rcases Nat.lt_or_ge a 2 with ha1 | ha2 <;> rcases Nat.lt_or_ge c 2 with hc1 | hc2
    · have e1 : a = 1 := by omega
      have e2 : c = 1 := by omega
      subst e1
      subst e2
      simp only [Nat.cast_one, one_pow, mul_one] at h
      rw [pow_add] at h
      rcases Nat.even_or_odd i with hie | hio <;> rcases Nat.even_or_odd k with hke | hko
      · exact Or.inl ⟨rfl, rfl, hie, hke⟩
      · exfalso
        rw [hie.neg_pow, hko.neg_pow] at h
        simp only [one_pow] at h
        linarith
      · exfalso
        rw [hio.neg_pow, hke.neg_pow] at h
        simp only [one_pow] at h
        linarith
      · exfalso
        rw [hio.neg_pow, hko.neg_pow] at h
        simp only [one_pow] at h
        linarith
    · have e1 : a = 1 := by omega
      subst e1
      have h' := (StringDenominators.string_identity_symm _ _ i k).mp h
      simp only [Nat.cast_one, one_pow, mul_one] at h'
      obtain ⟨rfl, rfl, rfl⟩ := (StringInteger.main c k i hc2 hk hi).mp h'
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    · have e2 : c = 1 := by omega
      subst e2
      simp only [Nat.cast_one, one_pow, mul_one] at h
      obtain ⟨rfl, rfl, rfl⟩ := (StringInteger.main a i k ha2 hi hk).mp h
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · exfalso
      omega
  · rintro (⟨rfl, rfl, hie, hke⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · simp only [Nat.cast_one]
      rw [hie.neg_pow, (hie.add hke).neg_pow]
      ring
    · norm_num
    · norm_num

-- Clearing denominators: for b = a/c the rational equation is equivalent to the
-- integer identity.
theorem rat_iff_int (a c i k : ℕ) (hc : 0 < c) :
    (((i : ℚ) + k) * (-((a : ℚ) / c)) ^ i = (k : ℚ) + (i : ℚ) * (-((a : ℚ) / c)) ^ (i + k)) ↔
    (((i : ℤ) + k) * (-(a : ℤ)) ^ i * (c : ℤ) ^ k
        = (k : ℤ) * (c : ℤ) ^ (i + k) + (i : ℤ) * (-(a : ℤ)) ^ (i + k)) := by
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hyp : (c : ℚ) ^ (i + k) ≠ 0 := pow_ne_zero _ hcq
  have ht : -(a : ℚ) = -((a : ℚ) / c) * c := by
    first
      | rw [neg_mul, div_mul_cancel₀ (a : ℚ) hcq]
      | field_simp
  have key : ((i : ℚ) + k) * (-(a : ℚ)) ^ i * (c : ℚ) ^ k
        - ((k : ℚ) * (c : ℚ) ^ (i + k) + (i : ℚ) * (-(a : ℚ)) ^ (i + k))
      = (c : ℚ) ^ (i + k) * (((i : ℚ) + k) * (-((a : ℚ) / c)) ^ i
        - ((k : ℚ) + (i : ℚ) * (-((a : ℚ) / c)) ^ (i + k))) := by
    rw [ht]
    simp only [mul_pow, pow_add]
    ring
  constructor
  · intro h
    have h1 : ((i : ℚ) + k) * (-(a : ℚ)) ^ i * (c : ℚ) ^ k
        - ((k : ℚ) * (c : ℚ) ^ (i + k) + (i : ℚ) * (-(a : ℚ)) ^ (i + k)) = 0 := by
      rw [key, sub_eq_zero.mpr h, mul_zero]
    have h2 := sub_eq_zero.mp h1
    exact_mod_cast h2
  · intro h
    have h2 : ((i : ℚ) + k) * (-(a : ℚ)) ^ i * (c : ℚ) ^ k
        = (k : ℚ) * (c : ℚ) ^ (i + k) + (i : ℚ) * (-(a : ℚ)) ^ (i + k) := by
      exact_mod_cast h
    have h1 := sub_eq_zero.mpr h2
    rw [key] at h1
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact absurd h3 hyp
    · exact sub_eq_zero.mp h3

-- Scope: complete rational classification. For b = a/c with a, c, i, k positive
-- naturals and gcd(a,c) = 1, (i+k)(-b)^i = k + i(-b)^(i+k) holds in ℚ iff
-- (b = 1, i and k even) or (a,c,i,k) = (2,1,1,2) or (1,2,2,1).
theorem rat_classify (a c i k : ℕ) (ha : 0 < a) (hc : 0 < c) (hi : 0 < i) (hk : 0 < k)
    (hac : Nat.Coprime a c) :
    (((i : ℚ) + k) * (-((a : ℚ) / c)) ^ i = (k : ℚ) + (i : ℚ) * (-((a : ℚ) / c)) ^ (i + k)) ↔
      ((a = 1 ∧ c = 1 ∧ Even i ∧ Even k) ∨ (a = 2 ∧ c = 1 ∧ i = 1 ∧ k = 2) ∨
        (a = 1 ∧ c = 2 ∧ i = 2 ∧ k = 1)) := by
  rw [rat_iff_int a c i k hc]
  exact int_classify a c i k ha hc hi hk hac

end StringClassify

#print axioms StringClassify.int_classify
#print axioms StringClassify.rat_classify
