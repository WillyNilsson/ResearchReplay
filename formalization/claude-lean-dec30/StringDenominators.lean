import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace StringDenominators

/-- Elementary bound `n < 2^n`, proved by induction. -/
lemma two_pow_gt (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    generalize hm : 2 ^ n = m at ih ⊢
    omega

/-- Scope: symmetry. The string identity for `(x,y,i,k)` is equivalent to the one
for `(y,x,k,i)`. The proof multiplies by `(-1)^(i+k)` and rearranges. -/
theorem string_identity_symm (x y : ℤ) (i k : ℕ) :
    (((i : ℤ) + k) * (-x) ^ i * y ^ k = (k : ℤ) * y ^ (i + k) + (i : ℤ) * (-x) ^ (i + k)) ↔
    (((k : ℤ) + i) * (-y) ^ k * x ^ i = (i : ℤ) * x ^ (k + i) + (k : ℤ) * (-y) ^ (k + i)) := by
  have hp : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
  have hq : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [neg_pow x i, neg_pow x (i + k), neg_pow y k, neg_pow y (k + i)]
  constructor
  · intro h
    linear_combination ((-1 : ℤ) ^ i * (-1) ^ k) * h
      - (((i : ℤ) + k) * (-1) ^ k * x ^ i * y ^ k) * hp
      + ((i : ℤ) * x ^ (i + k) * (-1) ^ k * (-1) ^ k) * hp
      + ((i : ℤ) * x ^ (i + k)) * hq
  · intro h
    linear_combination ((-1 : ℤ) ^ k * (-1) ^ i) * h
      - (((k : ℤ) + i) * (-1) ^ i * y ^ k * x ^ i) * hq
      + ((k : ℤ) * y ^ (k + i) * (-1) ^ i * (-1) ^ i) * hq
      + ((k : ℤ) * y ^ (k + i)) * hp

/-- Scope: for positive naturals `a,b,i,k` with `a,b` coprime, the vanishing identity
`(i+k)(-a)^i b^k = k b^(i+k) + i (-a)^(i+k)` in `ℤ` forces `a^i ∣ k` and `b^k ∣ i`,
hence `a = 1` or `b = 1`. -/
theorem string_zero_obstruction (a b i k : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi : 0 < i) (hk : 0 < k) (hab : Nat.Coprime a b)
    (h : ((i : ℤ) + k) * (-(a : ℤ)) ^ i * (b : ℤ) ^ k
        = (k : ℤ) * (b : ℤ) ^ (i + k) + (i : ℤ) * (-(a : ℤ)) ^ (i + k)) :
    a ^ i ∣ k ∧ b ^ k ∣ i ∧ (a = 1 ∨ b = 1) := by
  have h' := h
  rw [neg_pow (a : ℤ) i, neg_pow (a : ℤ) (i + k)] at h'
  have hs : (-1 : ℤ) ^ (i + k) * (-1) ^ (i + k) = 1 := by rw [← mul_pow]; norm_num
  have e1 : (k : ℤ) * (b : ℤ) ^ (i + k)
      = (a : ℤ) ^ i * (((i : ℤ) + k) * (-1) ^ i * (b : ℤ) ^ k
          - (i : ℤ) * (-1) ^ (i + k) * (a : ℤ) ^ k) := by
    linear_combination -h'
  have e2 : (i : ℤ) * (a : ℤ) ^ (i + k)
      = (b : ℤ) ^ k * ((-1) ^ (i + k) * (((i : ℤ) + k) * (-1) ^ i * (a : ℤ) ^ i
          - (k : ℤ) * (b : ℤ) ^ i)) := by
    linear_combination (-(-1 : ℤ) ^ (i + k)) * h' - ((i : ℤ) * (a : ℤ) ^ (i + k)) * hs
  have h1 : a ^ i ∣ k * b ^ (i + k) := by
    have : ((a ^ i : ℕ) : ℤ) ∣ ((k * b ^ (i + k) : ℕ) : ℤ) := by
      push_cast
      exact ⟨_, e1⟩
    exact Int.natCast_dvd_natCast.mp this
  have h2 : b ^ k ∣ i * a ^ (i + k) := by
    have : ((b ^ k : ℕ) : ℤ) ∣ ((i * a ^ (i + k) : ℕ) : ℤ) := by
      push_cast
      exact ⟨_, e2⟩
    exact Int.natCast_dvd_natCast.mp this
  have d1 : a ^ i ∣ k := (Nat.Coprime.pow i (i + k) hab).dvd_of_dvd_mul_right h1
  have d2 : b ^ k ∣ i := (Nat.Coprime.pow k (i + k) hab.symm).dvd_of_dvd_mul_right h2
  refine ⟨d1, d2, ?_⟩
  by_contra hne
  have ha2 : 2 ≤ a := by
    rcases Nat.lt_or_ge a 2 with hlt | hge
    · exfalso; apply hne; left; omega
    · exact hge
  have hb2 : 2 ≤ b := by
    rcases Nat.lt_or_ge b 2 with hlt | hge
    · exfalso; apply hne; right; omega
    · exact hge
  have hak : a ^ i ≤ k := Nat.le_of_dvd hk d1
  have hbi : b ^ k ≤ i := Nat.le_of_dvd hi d2
  have c1 : i < k :=
    lt_of_lt_of_le (two_pow_gt i) (le_trans (Nat.pow_le_pow_left ha2 i) hak)
  have c2 : k < i :=
    lt_of_lt_of_le (two_pow_gt k) (le_trans (Nat.pow_le_pow_left hb2 k) hbi)
  exact absurd (lt_trans c1 c2) (lt_irrefl i)

end StringDenominators

#print axioms StringDenominators.string_zero_obstruction
#print axioms StringDenominators.string_identity_symm
