import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Extremal orbit arithmetic for `m = p^n + 1`. This is purely elementary arithmetic modulo `m`.
No cutoff is used. There are no claims about cycles or group schemes.

Conventions:
* Residues are natural numbers in `[0, m)`.
* The positive half of `j` means `0 < j % m` and `2 * (j % m) < m`.
* The negative half means `m < 2 * (j % m)`.
* `negRes m x` is the residue of `-x` modulo `m`.
* `r p n m j = ∑_{u<n} ε(-p^u j)`, as in the manuscript.
-/

namespace IncidenceExtreme

/-- Indicator of the positive half `0 < j < m/2`, evaluated on the residue of `j` modulo `m`. -/
def eps (m j : ℕ) : ℕ := if 0 < j % m ∧ 2 * (j % m) < m then 1 else 0

/-- Residue of `-x` modulo `m`. -/
def negRes (m x : ℕ) : ℕ := (m - x % m) % m

/-- `r_j = ∑_{u=0}^{n-1} ε_{-p^u j}`. -/
def r (p n m j : ℕ) : ℕ := ∑ u ∈ Finset.range n, eps m (negRes m (p ^ u * j))

lemma key (b d : ℕ) :
    (b + 1) * (b + 1 + d) = ((b + 1 + d) + 1 - (b + 1)) + ((b + 1 + d) + 1) * b := by
  have h : (b + 1 + d) + 1 - (b + 1) = d + 1 := by omega
  rw [h]; ring

lemma pow_lt_half {p : ℕ} (hp : 2 ≤ p) (k n : ℕ) (hk : k < n) :
    2 * p ^ k < p ^ n + 1 := by
  have h1 : p ^ k ≤ p ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : p ^ n = p * p ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : 2 * p ^ (n - 1) ≤ p * p ^ (n - 1) := by
    nlinarith [Nat.zero_le (p ^ (n - 1))]
  omega

lemma mod_low {p n k : ℕ} (hp : 2 ≤ p) (hk : k < n) :
    p ^ k % (p ^ n + 1) = p ^ k := by
  have := pow_lt_half hp k n hk
  exact Nat.mod_eq_of_lt (by omega)

lemma mod_high {p n k : ℕ} (hp : 2 ≤ p) (hk : k < n) :
    p ^ (k + n) % (p ^ n + 1) = p ^ n + 1 - p ^ k := by
  have hpos : 0 < p ^ k := pow_pos (by omega) k
  have hlt := pow_lt_half hp k n hk
  obtain ⟨b, hb⟩ : ∃ b, p ^ k = b + 1 := ⟨p ^ k - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, p ^ n = b + 1 + d := ⟨p ^ n - (b + 1), by omega⟩
  rw [pow_add, hb, hd, key b d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Scope: the orbit of `1` under multiplication by `p` modulo `m = p^n+1` has length exactly `2n`.
That is, `p^(2n) ≡ 1` and `p^k ≢ 1` for `0 < k < 2n`. -/
theorem orbit_length {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    p ^ (2 * n) % (p ^ n + 1) = 1 ∧
      ∀ k, 0 < k → k < 2 * n → p ^ k % (p ^ n + 1) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · have e : p ^ (2 * n) = p ^ n * p ^ n := by rw [two_mul, pow_add]
    obtain ⟨c, hc⟩ : ∃ c, p ^ n = c + 1 :=
      ⟨p ^ n - 1, by have := pow_pos (show 0 < p by omega) n; omega⟩
    rw [e, hc, show (c + 1) * (c + 1) = 1 + (c + 1 + 1) * c by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · intro k hk0 hk2 h
    by_cases hkn : k < n
    · rw [mod_low hp hkn] at h
      have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk0
      rw [pow_one] at h1
      omega
    · have hj : k - n < n := by omega
      have e : k = (k - n) + n := by omega
      rw [e, mod_high hp hj] at h
      have := Nat.pow_lt_pow_right (by omega : 1 < p) hj
      omega

/-- Scope: the `2n` orbit representatives `p^k % m` for `0 ≤ k < 2n` are pairwise distinct. -/
theorem orbit_injective {p n : ℕ} (hp : 2 ≤ p) (i j : ℕ) (hi : i < 2 * n) (hj : j < 2 * n)
    (h : p ^ i % (p ^ n + 1) = p ^ j % (p ^ n + 1)) : i = j := by
  have inj := Nat.pow_right_injective hp
  rcases Nat.lt_or_ge i n with hi' | hi' <;> rcases Nat.lt_or_ge j n with hj' | hj'
  · rw [mod_low hp hi', mod_low hp hj'] at h
    exact inj h
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + n := ⟨j - n, by omega⟩
    rw [mod_low hp hi', mod_high hp (by omega : j' < n)] at h
    have := pow_lt_half hp i n hi'
    have := pow_lt_half hp j' n (by omega)
    omega
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + n := ⟨i - n, by omega⟩
    rw [mod_low hp hj', mod_high hp (by omega : i' < n)] at h
    have := pow_lt_half hp j n hj'
    have := pow_lt_half hp i' n (by omega)
    omega
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + n := ⟨i - n, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + n := ⟨j - n, by omega⟩
    rw [mod_high hp (by omega : i' < n), mod_high hp (by omega : j' < n)] at h
    have := pow_lt_half hp i' n (by omega)
    have := pow_lt_half hp j' n (by omega)
    have e : p ^ i' = p ^ j' := by omega
    have := inj e
    omega

/-- Scope: for `0 ≤ k < n`, the representative of `p^k` modulo `m` is `p^k` itself.
It lies in the positive half `0 < p^k < m/2`. -/
theorem low_half {p n k : ℕ} (hp : 2 ≤ p) (hk : k < n) :
    p ^ k % (p ^ n + 1) = p ^ k ∧ 0 < p ^ k % (p ^ n + 1) ∧
      2 * (p ^ k % (p ^ n + 1)) < p ^ n + 1 := by
  rw [mod_low hp hk]
  exact ⟨rfl, pow_pos (by omega) k, pow_lt_half hp k n hk⟩

/-- Scope: for `0 ≤ k < n`, the representative of `p^(k+n)` modulo `m` is `m - p^k`.
It lies in the negative half `m/2 < m - p^k < m`. -/
theorem high_half {p n k : ℕ} (hp : 2 ≤ p) (hk : k < n) :
    p ^ (k + n) % (p ^ n + 1) = p ^ n + 1 - p ^ k ∧
      p ^ n + 1 < 2 * (p ^ (k + n) % (p ^ n + 1)) ∧
      p ^ (k + n) % (p ^ n + 1) < p ^ n + 1 := by
  rw [mod_high hp hk]
  have := pow_lt_half hp k n hk
  have := pow_pos (show 0 < p by omega) k
  refine ⟨rfl, by omega, by omega⟩

/-- Scope: `r_1 = 0` for `m = p^n + 1`, computed as the actual finite sum. -/
theorem r_one {p n : ℕ} (hp : 2 ≤ p) : r p n (p ^ n + 1) 1 = 0 := by
  unfold r
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.mem_range] at hu
  have hlt := pow_lt_half hp u n hu
  have hpos : 0 < p ^ u := pow_pos (by omega) u
  have e : (p ^ n + 1 - p ^ u) % (p ^ n + 1) = p ^ n + 1 - p ^ u :=
    Nat.mod_eq_of_lt (by omega)
  unfold eps negRes
  simp only [mul_one, mod_low hp hu, e]
  split_ifs with hc
  · omega
  · rfl

/-- Scope: `r_{m-1} = n` for `m = p^n + 1`, computed as the actual finite sum. -/
theorem r_last {p n : ℕ} (hp : 2 ≤ p) : r p n (p ^ n + 1) (p ^ n + 1 - 1) = n := by
  have hterm : ∀ u ∈ Finset.range n,
      eps (p ^ n + 1) (negRes (p ^ n + 1) (p ^ u * (p ^ n + 1 - 1))) = 1 := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hlt := pow_lt_half hp u n hu
    have hpos : 0 < p ^ u := pow_pos (by omega) u
    have e1 : p ^ n + 1 - (p ^ n + 1 - p ^ u) = p ^ u := by omega
    have e2 : p ^ u * (p ^ n + 1 - 1) = p ^ (u + n) := by
      rw [Nat.add_sub_cancel, pow_add]
    unfold eps negRes
    rw [e2, mod_high hp hu, e1]
    simp only [mod_low hp hu]
    split_ifs with hc
    · rfl
    · exfalso; exact hc ⟨hpos, hlt⟩
  unfold r
  rw [Finset.sum_congr rfl hterm]
  simp

end IncidenceExtreme

#print axioms IncidenceExtreme.orbit_length
#print axioms IncidenceExtreme.orbit_injective
#print axioms IncidenceExtreme.low_half
#print axioms IncidenceExtreme.high_half
#print axioms IncidenceExtreme.r_one
#print axioms IncidenceExtreme.r_last
