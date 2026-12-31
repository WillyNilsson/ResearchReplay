import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ContactDigit

Formalization of the exact digit formula (4) of §5 of the "contact" note:
any sequence `δ : ℕ → ℕ` with `δ 1 = 0`, `δ 2 = 1` and the Catalan gluing
recurrence (3)  `δ (2r + L) = 3 r² + δ L`  for `r = 1, 2, 4, …` and `1 ≤ L ≤ 2r`
satisfies

* `δ (1 + 2m) = 3 D(m)` and `δ (2 + 2m) = 1 + 3 D(m)`, where `D m` is the
  base-four number whose digits are the binary digits of `m`
  (defined recursively by `D m = m % 2 + 4 D (m / 2)`, `D 0 = 0`);
  equivalently `δ N = (N-1) % 2 + 3 D((N-1)/2)` for `N ≥ 1`, i.e.
  `δ N = ε₀ + 3 ∑_{j ≥ 1} ε_j 4^(j-1)` where `N - 1 = ∑ ε_j 2^j`;
* the envelopes `⌊N/2⌋² ≤ δ N` and `4 δ N ≤ 1 + 3 (N-1)²`;
* the exact values `δ (2^j) = 4^(j-1)` and `δ (2^j + 1) = 3·4^(j-1)` for `j ≥ 1`.

The recurrence (3) itself (proved in §4 of the paper from Padé-type arguments)
is taken as the hypothesis `Contact δ`; the digit identity is *not* assumed.
-/

namespace ContactDigit

/-- Base-four number whose base-four digits are the binary digits of `m`. -/
def D (m : ℕ) : ℕ := if h : m = 0 then 0 else m % 2 + 4 * D (m / 2)
decreasing_by omega

/-- The hypotheses: initial values and the gluing recurrence (3) with `r = 2^k`. -/
def Contact (δ : ℕ → ℕ) : Prop :=
  δ 1 = 0 ∧ δ 2 = 1 ∧
    ∀ k L : ℕ, 1 ≤ L → L ≤ 2 * 2 ^ k → δ (2 * 2 ^ k + L) = 3 * (2 ^ k) ^ 2 + δ L

theorem D_zero : D 0 = 0 := by
  rw [D]
  simp

theorem D_eq (x : ℕ) : D x = x % 2 + 4 * D (x / 2) := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h
    simp [D_zero]
  · conv_lhs => rw [D]
    rw [dif_neg (show x ≠ 0 by omega)]

theorem sq4 (k : ℕ) : ((2 : ℕ) ^ k) ^ 2 = 4 ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem exists_pow : ∀ m : ℕ, 0 < m → ∃ k, 2 ^ k ≤ m ∧ m < 2 * 2 ^ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 2 with h | h
    · exact ⟨0, by simp only [pow_zero]; omega, by simp only [pow_zero]; omega⟩
    · obtain ⟨k, hk1, hk2⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

/-- Removing the leading binary digit of `m`. -/
theorem D_split : ∀ k m : ℕ, 2 ^ k ≤ m → m < 2 * 2 ^ k → D m = 4 ^ k + D (m - 2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro m h1 h2
    simp only [pow_zero] at *
    have : m = 1 := by omega
    subst this
    rw [D_eq 1]
    norm_num [D_zero]
  | succ k ih =>
    intro m h1 h2
    have e2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e2] at h1 h2 ⊢
    have hq := ih (m / 2) (by omega) (by omega)
    rw [D_eq m, D_eq (m - 2 * 2 ^ k), hq]
    have a : (m - 2 * 2 ^ k) % 2 = m % 2 := by omega
    have b : (m - 2 * 2 ^ k) / 2 = m / 2 - 2 ^ k := by omega
    rw [a, b]
    ring

theorem D_bounds : ∀ m : ℕ, D m ≤ m ^ 2 ∧ m ^ 2 + 2 * m ≤ 3 * D m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp [D_zero]
    · obtain ⟨q, hq⟩ : ∃ q, q = m / 2 := ⟨_, rfl⟩
      obtain ⟨ih1, ih2⟩ := ih q (by omega)
      have hD := D_eq m
      rw [← hq] at hD
      rcases Nat.mod_two_eq_zero_or_one m with hb | hb
      · rw [hb] at hD
        have hm : m = 2 * q := by omega
        rw [hm] at hD ⊢
        constructor <;> nlinarith
      · rw [hb] at hD
        have hm : m = 2 * q + 1 := by omega
        rw [hm] at hD ⊢
        constructor <;> nlinarith

-- Scope: recursive form of the exact binary formula (4):
-- δ(1+2m) = 3 D(m), δ(2+2m) = 1 + 3 D(m), derived only from `Contact δ`.
theorem main (δ : ℕ → ℕ) (hδ : Contact δ) :
    ∀ m : ℕ, δ (1 + 2 * m) = 3 * D m ∧ δ (2 + 2 * m) = 1 + 3 * D m := by
  obtain ⟨h1, h2, hrec⟩ := hδ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp [h1, h2, D_zero]
    · obtain ⟨k, hk1, hk2⟩ := exists_pow m hpos
      have hP : 0 < 2 ^ k := pow_pos (by norm_num) k
      have hD := D_split k m hk1 hk2
      have hsq := sq4 k
      obtain ⟨ih1, ih2⟩ := ih (m - 2 ^ k) (by omega)
      constructor
      · have e := hrec k (1 + 2 * (m - 2 ^ k)) (by omega) (by omega)
        have hs : 1 + 2 * m = 2 * 2 ^ k + (1 + 2 * (m - 2 ^ k)) := by omega
        rw [hs, e, hsq, ih1, hD]
        ring
      · have e := hrec k (2 + 2 * (m - 2 ^ k)) (by omega) (by omega)
        have hs : 2 + 2 * m = 2 * 2 ^ k + (2 + 2 * (m - 2 ^ k)) := by omega
        rw [hs, e, hsq, ih2, hD]
        ring

-- Scope: the exact normalized binary formula (4) for every N ≥ 1:
-- δ N = (low bit of N-1) + 3 · D((N-1)/2).
theorem delta_formula (δ : ℕ → ℕ) (hδ : Contact δ) (N : ℕ) (hN : 1 ≤ N) :
    δ N = (N - 1) % 2 + 3 * D ((N - 1) / 2) := by
  obtain ⟨a, b⟩ := main δ hδ ((N - 1) / 2)
  rcases Nat.mod_two_eq_zero_or_one (N - 1) with h | h
  · have e : 1 + 2 * ((N - 1) / 2) = N := by omega
    rw [e] at a
    rw [h, a]
    omega
  · have e : 2 + 2 * ((N - 1) / 2) = N := by omega
    rw [e] at b
    rw [h, b]

-- Scope: lower envelope ⌊N/2⌋² ≤ δ N for N ≥ 1.
theorem lower_envelope (δ : ℕ → ℕ) (hδ : Contact δ) (N : ℕ) (hN : 1 ≤ N) :
    (N / 2) ^ 2 ≤ δ N := by
  obtain ⟨a, b⟩ := main δ hδ ((N - 1) / 2)
  obtain ⟨u, l⟩ := D_bounds ((N - 1) / 2)
  generalize hm : (N - 1) / 2 = m at a b u l
  rcases Nat.mod_two_eq_zero_or_one (N - 1) with h | h
  · have e : 1 + 2 * m = N := by omega
    have e1 : N / 2 = m := by omega
    rw [e] at a
    rw [e1, a]
    nlinarith
  · have e : 2 + 2 * m = N := by omega
    have e1 : N / 2 = m + 1 := by omega
    rw [e] at b
    rw [e1, b]
    nlinarith

-- Scope: upper envelope 4 δ N ≤ 1 + 3 (N-1)² for N ≥ 1.
theorem upper_envelope (δ : ℕ → ℕ) (hδ : Contact δ) (N : ℕ) (hN : 1 ≤ N) :
    4 * δ N ≤ 1 + 3 * (N - 1) ^ 2 := by
  obtain ⟨a, b⟩ := main δ hδ ((N - 1) / 2)
  obtain ⟨u, l⟩ := D_bounds ((N - 1) / 2)
  generalize hm : (N - 1) / 2 = m at a b u l
  rcases Nat.mod_two_eq_zero_or_one (N - 1) with h | h
  · have e : 1 + 2 * m = N := by omega
    have e2 : N - 1 = 2 * m := by omega
    rw [e] at a
    rw [e2, a]
    nlinarith
  · have e : 2 + 2 * m = N := by omega
    have e2 : N - 1 = 2 * m + 1 := by omega
    rw [e] at b
    rw [e2, b]
    nlinarith

theorem delta_pow_aux (δ : ℕ → ℕ) (hδ : Contact δ) (i : ℕ) : δ (2 ^ (i + 1)) = 4 ^ i := by
  obtain ⟨h1, h2, hrec⟩ := hδ
  induction i with
  | zero => norm_num [h2]
  | succ i ih =>
    have hp : 0 < 2 ^ (i + 1) := pow_pos (by norm_num) (i + 1)
    have e := hrec i (2 ^ (i + 1)) (by omega) (by rw [pow_succ]; omega)
    have hs : (2 : ℕ) ^ (i + 1 + 1) = 2 * 2 ^ i + 2 ^ (i + 1) := by ring
    rw [hs, e, ih, sq4]
    ring

-- Scope: exact value δ(2^j) = 4^(j-1) for j ≥ 1.
theorem delta_pow (δ : ℕ → ℕ) (hδ : Contact δ) (j : ℕ) (hj : 1 ≤ j) :
    δ (2 ^ j) = 4 ^ (j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact delta_pow_aux δ hδ i

-- Scope: exact value δ(2^j + 1) = 3·4^(j-1) for j ≥ 1.
theorem delta_pow_add_one (δ : ℕ → ℕ) (hδ : Contact δ) (j : ℕ) (hj : 1 ≤ j) :
    δ (2 ^ j + 1) = 3 * 4 ^ (j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hp : 0 < 2 ^ i := pow_pos (by norm_num) i
  have hD := D_split i (2 ^ i) le_rfl (by omega)
  rw [Nat.sub_self, D_zero, Nat.add_zero] at hD
  have hs : (2 : ℕ) ^ (i + 1) + 1 = 1 + 2 * 2 ^ i := by ring
  rw [hs, (main δ hδ (2 ^ i)).1, hD]

#print axioms ContactDigit.main
#print axioms ContactDigit.delta_formula
#print axioms ContactDigit.lower_envelope
#print axioms ContactDigit.upper_envelope
#print axioms ContactDigit.delta_pow
#print axioms ContactDigit.delta_pow_add_one

end ContactDigit
