import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SpacedOrientation

/-- The residue of `h * (j + k n)` modulo `3n`; for `k = 0,1,2` these are the
numerators of the conjugated labels `{h a}, {h b}, {h c}` with `a = j/(3n)`,
`b = a + 1/3`, `c = a + 2/3`.  The third containing it is `res / n`. -/
def res (n h j k : ℕ) : ℕ := (h * (j + k * n)) % (3 * n)

lemma res_div (n h j k : ℕ) (hn : 0 < n) :
    res n h j k / n = (h * j / n + h * k) % 3 := by
  unfold res
  rw [show 3 * n = n * 3 by ring, Nat.mod_mul_right_div_self]
  rw [show h * (j + k * n) = h * j + (h * k) * n by ring, Nat.add_mul_div_right _ _ hn]

lemma res_mod (n h j k : ℕ) : res n h j k % n = h * j % n := by
  unfold res
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n 3)]
  rw [show h * (j + k * n) = h * j + (h * k) * n by ring, Nat.add_mul_mod_self_right]

lemma h_mod3 (n h : ℕ) (hc : Nat.Coprime h (3 * n)) : h % 3 ≠ 0 := by
  intro h0
  have h3 : 3 ∣ h := Nat.dvd_of_mod_eq_zero h0
  have hd : 3 ∣ Nat.gcd h (3 * n) := Nat.dvd_gcd h3 (dvd_mul_right 3 n)
  have hg : Nat.gcd h (3 * n) = 1 := hc
  rw [hg] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

lemma res_mod_ne (n h j : ℕ) (hc : Nat.Coprime h (3 * n)) (hj : ¬ n ∣ j) (k : ℕ) :
    res n h j k % n ≠ 0 := by
  rw [res_mod]
  intro h0
  have hd : n ∣ h * j := Nat.dvd_of_mod_eq_zero h0
  have hcn : Nat.Coprime n h :=
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left n 3) hc).symm
  apply hj
  exact hcn.dvd_of_dvd_mul_left hd

-- Scope: for all n ≥ 1, h coprime to 3n and j not a multiple of n, the three
-- residues of h·j, h·(j+n), h·(j+2n) mod 3n avoid the boundaries 0, n, 2n
-- (they are not multiples of n), lie in [0,3n), and occupy pairwise distinct
-- thirds; hence each third contains exactly one of them.
theorem one_per_third (n h j : ℕ) (hn : 0 < n) (hc : Nat.Coprime h (3 * n))
    (hj : ¬ n ∣ j) :
    (∀ k, res n h j k % n ≠ 0) ∧ (∀ k, res n h j k < 3 * n) ∧
    (∀ k, res n h j k / n < 3) ∧
    res n h j 0 / n ≠ res n h j 1 / n ∧ res n h j 0 / n ≠ res n h j 2 / n ∧
    res n h j 1 / n ≠ res n h j 2 / n ∧
    (∀ t, t < 3 → ∃ k, k < 3 ∧ res n h j k / n = t) := by
  have h3 := h_mod3 n h hc
  have hd : res n h j 0 / n ≠ res n h j 1 / n ∧ res n h j 0 / n ≠ res n h j 2 / n ∧
      res n h j 1 / n ≠ res n h j 2 / n ∧ res n h j 0 / n < 3 ∧
      res n h j 1 / n < 3 ∧ res n h j 2 / n < 3 := by
    have e0 := res_div n h j 0 hn
    have e1 := res_div n h j 1 hn
    have e2 := res_div n h j 2 hn
    generalize h * j / n = A at e0 e1 e2
    generalize res n h j 0 / n = a0 at e0 ⊢
    generalize res n h j 1 / n = a1 at e1 ⊢
    generalize res n h j 2 / n = a2 at e2 ⊢
    omega
  obtain ⟨d01, d02, d12, l0, l1, l2⟩ := hd
  refine ⟨fun k => res_mod_ne n h j hc hj k, fun k => Nat.mod_lt _ (by omega),
    fun k => ?_, d01, d02, d12, ?_⟩
  · rw [res_div n h j k hn]
    exact Nat.mod_lt _ (by norm_num)
  · intro t ht
    have key : res n h j 0 / n = t ∨ res n h j 1 / n = t ∨ res n h j 2 / n = t := by
      generalize res n h j 0 / n = a0 at *
      generalize res n h j 1 / n = a1 at *
      generalize res n h j 2 / n = a2 at *
      omega
    rcases key with k0 | k1 | k2
    · exact ⟨0, by norm_num, k0⟩
    · exact ⟨1, by norm_num, k1⟩
    · exact ⟨2, by norm_num, k2⟩

/-- ε(h): +1 if h ≡ 1 mod 3, −1 otherwise. -/
def eps (h : ℕ) : ℤ := if h % 3 = 1 then 1 else -1

lemma eps_cases (n h : ℕ) (hc : Nat.Coprime h (3 * n)) :
    (h % 3 = 1 ∧ eps h = 1) ∨ (h % 3 = 2 ∧ eps h = -1) := by
  have := h_mod3 n h hc
  unfold eps
  split_ifs <;> omega

/-- Circle weight of a reference line in the third `t`: first third scalar +1,
middle third the line weight `c` (= ε(h)·s), last third scalar −1. -/
def circWeight (c : ℤ) (t : ℕ) : ℤ := if t = 0 then 1 else if t = 1 then c else -1

/-- Scalar weight of a definite plane W_a: +1 in the first third, −1 in the last. -/
def scalarWeight (t : ℕ) : ℤ := if t = 0 then 1 else -1

-- Scope: circle calculation for E_a^s. The conjugate of R_a^s ⊗ R_b^s ⊗ R_c^s
-- has total weight ε(h)·s (valid for any integer s, in particular s = ±1).
theorem E_weight (n h j : ℕ) (s : ℤ) (hn : 0 < n) (hc : Nat.Coprime h (3 * n))
    (hj : ¬ n ∣ j) :
    circWeight (eps h * s) (res n h j 0 / n) + circWeight (eps h * s) (res n h j 1 / n)
      + circWeight (eps h * s) (res n h j 2 / n) = eps h * s := by
  obtain ⟨-, -, hlt, d01, d02, d12, -⟩ := one_per_third n h j hn hc hj
  have l0 := hlt 0
  have l1 := hlt 1
  have l2 := hlt 2
  generalize eps h * s = c
  generalize res n h j 0 / n = a0 at l0 d01 d02 ⊢
  generalize res n h j 1 / n = a1 at l1 d01 d12 ⊢
  generalize res n h j 2 / n = a2 at l2 d02 d12 ⊢
  unfold circWeight
  split_ifs <;> omega

-- Scope: circle calculation for U_a^s with the two auxiliary labels b, c.
-- If the first label is split ({ha} in the middle third), the two auxiliary
-- weights cancel, so only the split action of W_a survives. Otherwise
-- (compact case) the scalar of W_a plus the two auxiliary weights is ε(h)·s.
theorem U_weight (n h j : ℕ) (s : ℤ) (hn : 0 < n) (hc : Nat.Coprime h (3 * n))
    (hj : ¬ n ∣ j) :
    (res n h j 0 / n = 1 →
      circWeight (eps h * s) (res n h j 1 / n)
        + circWeight (eps h * s) (res n h j 2 / n) = 0) ∧
    (res n h j 0 / n ≠ 1 →
      scalarWeight (res n h j 0 / n) + circWeight (eps h * s) (res n h j 1 / n)
        + circWeight (eps h * s) (res n h j 2 / n) = eps h * s) := by
  obtain ⟨-, -, hlt, d01, d02, d12, -⟩ := one_per_third n h j hn hc hj
  have l0 := hlt 0
  have l1 := hlt 1
  have l2 := hlt 2
  generalize eps h * s = c
  generalize res n h j 0 / n = a0 at l0 d01 d02 ⊢
  generalize res n h j 1 / n = a1 at l1 d01 d12 ⊢
  generalize res n h j 2 / n = a2 at l2 d02 d12 ⊢
  unfold circWeight scalarWeight
  constructor
  · intro hx
    split_ifs <;> omega
  · intro hx
    split_ifs <;> omega

end SpacedOrientation

#print axioms SpacedOrientation.one_per_third
#print axioms SpacedOrientation.E_weight
#print axioms SpacedOrientation.U_weight
