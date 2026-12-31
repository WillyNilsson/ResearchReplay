-- Module: MassSerre
--
-- What is formalized (Lemma `self` and estimate (self1) of the source).
--
-- The categorical facts are NOT formalized. They enter only as explicit numeric
-- hypotheses about real sequences:
--
--  * `h j` stands for h(C, T^j C) with T = S[-2], and `a` stands for h²(C,C) = h⁰(C,TC).
--    The source derives `a^j ≤ h(C,T^j C)` from these facts:
--      - Serre duality;
--      - unique factorization of maps C → TC through the phase-φ top;
--      - the monomorphism C^{⊕a} → TC in P(φ), using that C is simple with End = k;
--      - the triangle C^{⊕a} → TC → D with D ∈ D_{≤φ};
--      - the vanishing Hom(C, T^j D[-1]) = 0.
--    These are encoded by the hypotheses `h 0 ≥ 1` (h(C,C) ≥ h⁰(C,C) = 1) and
--    `h (j+1) ≥ a * h j`.
--  * `u j` stands for h(G, T^j G) for a split generator G. The finite construction
--    of TG from shifts of G with B leaves gives `u (j+1) ≤ B * u j`.
--  * Building C from G in each variable gives `h j ≤ K * u j`, with K = B_C
--    independent of j.
--  * For (self1), three further inputs are taken as hypotheses:
--      - the Euler identity χ(C,C) = h⁰ - h¹ + h²;
--      - h⁰(C,C) = 1, since C is stable;
--      - the continuity bound |χ(C,C)| ≤ K' |Z(C)|², taken as a hypothesis.
--    The source also uses that the other self-Ext groups vanish under (i); this is
--    built into the shape of the Euler identity used here.
--
-- No limits or j-th roots are used. The proof uses induction and the Bernoulli
-- inequality.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MassSerre

theorem pow_le_seq (h : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) (h0 : 1 ≤ h 0)
    (hs : ∀ j, a * h j ≤ h (j + 1)) : ∀ j : ℕ, a ^ j ≤ h j := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ n ih =>
    calc a ^ (n + 1) = a * a ^ n := by ring
      _ ≤ a * h n := mul_le_mul_of_nonneg_left ih ha
      _ ≤ h (n + 1) := hs n

theorem seq_le_pow (u : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ j, u (j + 1) ≤ B * u j) : ∀ j : ℕ, u j ≤ B ^ j * u 0 := by
  intro j
  induction j with
  | zero => simp
  | succ n ih =>
    calc u (n + 1) ≤ B * u n := hs n
      _ ≤ B * (B ^ n * u 0) := mul_le_mul_of_nonneg_left ih hB
      _ = B ^ (n + 1) * u 0 := by ring

theorem bernoulli (d : ℝ) (hd : 0 ≤ d) : ∀ n : ℕ, 1 + (n : ℝ) * d ≤ (1 + d) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + d)
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (mul_nonneg hd hd)]

-- Scope: uniform self-extension bound a ≤ B (Lemma `self`, with the categorical
-- inputs encoded as the numeric hypotheses described above).
theorem self_ext_bound (h u : ℕ → ℝ) (a B K : ℝ)
    (hB : 0 < B) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (h0 : 1 ≤ h 0)
    (hh : ∀ j, a * h j ≤ h (j + 1))
    (hu : ∀ j, u (j + 1) ≤ B * u j)
    (hhu : ∀ j, h j ≤ K * u j) : a ≤ B := by
  by_contra hlt
  push_neg at hlt
  set r := a / B with hr
  have hr1 : 1 < r := (one_lt_div hB).mpr hlt
  have har : a = r * B := by rw [hr, div_mul_cancel₀ a (ne_of_gt hB)]
  have hpow := pow_le_seq h a ha h0 hh
  have hupow := seq_le_pow u B (le_of_lt hB) hu
  have key : ∀ n : ℕ, r ^ n ≤ K * u 0 := by
    intro n
    have hBn : 0 < B ^ n := pow_pos hB n
    have e1 : a ^ n ≤ K * (B ^ n * u 0) :=
      le_trans (hpow n) (le_trans (hhu n) (mul_le_mul_of_nonneg_left (hupow n) hK))
    have e2 : r ^ n * B ^ n ≤ (K * u 0) * B ^ n := by
      have : a ^ n = r ^ n * B ^ n := by rw [har, mul_pow]
      rw [← this]
      linarith [e1]
    exact le_of_mul_le_mul_right e2 hBn
  obtain ⟨n, hn⟩ := exists_nat_gt ((K * u 0) / (r - 1))
  have hd : 0 < r - 1 := by linarith
  have hn' : K * u 0 < (n : ℝ) * (r - 1) := (div_lt_iff₀ hd).mp hn
  have hb := bernoulli (r - 1) (le_of_lt hd) n
  rw [show 1 + (r - 1) = r by ring] at hb
  have := key n
  linarith

-- Scope: estimate (self1), h¹(C,C) ≤ 1 + B + K'|Z(C)|². Here `a` plays the role of
-- h²(C,C), and `e0`, `e1` play h⁰(C,C) and h¹(C,C). The Euler identity, h⁰ = 1 and
-- the continuity bound on χ (with M = |Z(C)|) are hypotheses.
theorem self_ext_h1 (h u : ℕ → ℝ) (a B K K' M e0 e1 chi : ℝ)
    (hB : 0 < B) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (h0 : 1 ≤ h 0)
    (hh : ∀ j, a * h j ≤ h (j + 1))
    (hu : ∀ j, u (j + 1) ≤ B * u j)
    (hhu : ∀ j, h j ≤ K * u j)
    (he0 : e0 = 1)
    (heul : chi = e0 - e1 + a)
    (hchi : |chi| ≤ K' * M ^ 2) :
    e1 ≤ 1 + B + K' * M ^ 2 := by
  have hab := self_ext_bound h u a B K hB ha hK h0 hh hu hhu
  have := neg_abs_le chi
  linarith

end MassSerre

#print axioms MassSerre.self_ext_bound
#print axioms MassSerre.self_ext_h1
