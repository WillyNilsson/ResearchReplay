import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Suffix lengths (linear complexity of suffixes) — Nilsson, §1–2

We work over an arbitrary field `K` with a coefficient sequence `c : ℕ → K`.

* `W c n j = ∑_{i=j+1}^{n} c_i s^{i-j-1}`.
* `Adm c n j l` : some `P, Q` satisfy `Q(0)=1`, `deg Q ≤ l` and `deg P < l`
  (degree bounds stated by vanishing coefficients), and `s^{n-j} ∣ Q W - P`.
* `L c n j` is the least admissible `l`.

Proved: `L ≤ n-j`, `L_{n,n}=0`, minimality, estimate (2), monotonicity in `n`,
the lower bound at a strict jump, and the jump rule (3).

Isolated hypothesis: for (3) we assume the paper's surjectivity / Bezout step.
For some minimal pair `(P,Q)` at `(n,j)`, the monomial `s^{n-j}` lies in the
image of `(P',Q') ↦ P'Q - PQ'`, where `deg P' < d`, `deg Q' ≤ d` and
`d = max(l, n-j+1-l)`. This statement concerns only `P,Q`. The normalisation
`Q'(0)=1`, the congruence argument and the lower bound are all proved.

Not formalised: the claim that a nonrational series has infinitely many jumps.
-/

open Polynomial

namespace SuffixLengths

variable {K : Type*} [Field K]

/-- `W_{n,j}(s) = ∑_{i=j+1}^{n} c_i s^{i-j-1}`. -/
noncomputable def W (c : ℕ → K) (n j : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (n - j), C (c (j + 1 + i)) * X ^ i

/-- Admissibility of the bound `l` at `(n,j)`. -/
abbrev Adm (c : ℕ → K) (n j l : ℕ) : Prop :=
  ∃ P Q : K[X], Q.coeff 0 = 1 ∧ (∀ m, l < m → Q.coeff m = 0) ∧
    (∀ m, l ≤ m → P.coeff m = 0) ∧ X ^ (n - j) ∣ Q * W c n j - P

theorem X_dvd_sub_C (f : K[X]) : X ∣ f - C (f.coeff 0) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coeff_add, map_add]
    have e : p + q - (C (p.coeff 0) + C (q.coeff 0))
        = (p - C (p.coeff 0)) + (q - C (q.coeff 0)) := by ring
    rw [e]
    exact dvd_add hp hq
  | monomial k a =>
    cases k with
    | zero =>
      rw [Polynomial.monomial_zero_left, Polynomial.coeff_C_zero, sub_self]
      exact dvd_zero _
    | succ k =>
      have h0 : (monomial (k + 1) a).coeff 0 = 0 := by
        rw [Polynomial.coeff_monomial]; simp
      rw [h0, map_zero, sub_zero, ← Polynomial.C_mul_X_pow_eq_monomial]
      exact ⟨C a * X ^ k, by ring⟩

theorem X_dvd_iff' {f : K[X]} : X ∣ f ↔ f.coeff 0 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [Polynomial.coeff_X_mul_zero]
  · intro h
    have := X_dvd_sub_C f
    rw [h, map_zero, sub_zero] at this
    exact this

theorem one_coeff_zero : (1 : K[X]).coeff 0 = 1 := by
  rw [Polynomial.coeff_one]; simp

theorem W_succ (c : ℕ → K) {n j : ℕ} (h : j < n) :
    W c n j = C (c (j + 1)) + X * W c n (j + 1) := by
  have hn : n - j = (n - (j + 1)) + 1 := by omega
  unfold W
  rw [hn, Finset.sum_range_succ', Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.range (n - (j + 1)), C (c (j + 1 + (i + 1))) * X ^ (i + 1)
      = X * (C (c (j + 1 + 1 + i)) * X ^ i) := by
    intro i _
    have : j + 1 + (i + 1) = j + 1 + 1 + i := by omega
    rw [this]; ring
  rw [Finset.sum_congr rfl h1]
  simp only [add_zero, pow_zero, mul_one]
  ring

theorem W_succ_n (c : ℕ → K) {n j : ℕ} (h : j ≤ n) :
    W c (n + 1) j = W c n j + C (c (n + 1)) * X ^ (n - j) := by
  have hn : n + 1 - j = (n - j) + 1 := by omega
  have hc : j + 1 + (n - j) = n + 1 := by omega
  unfold W
  rw [hn, Finset.sum_range_succ, hc]

theorem sum_coeff_high (a : ℕ → K) (m : ℕ) :
    ∀ k, k ≤ m → (∑ i ∈ Finset.range k, C (a i) * X ^ i).coeff m = 0
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Finset.sum_range_succ, Polynomial.coeff_add, sum_coeff_high a m k (by omega),
      zero_add, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | (exfalso; omega) | rfl

theorem W_coeff_high (c : ℕ → K) (n j m : ℕ) (hm : n - j ≤ m) :
    (W c n j).coeff m = 0 := by
  unfold W
  exact sum_coeff_high (fun i => c (j + 1 + i)) m (n - j) hm

theorem one_coeff_high (l m : ℕ) (hm : l < m) : (1 : K[X]).coeff m = 0 := by
  rw [Polynomial.coeff_one]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem adm_mono {c : ℕ → K} {n j l l' : ℕ} (h : l ≤ l') (ha : Adm c n j l) :
    Adm c n j l' := by
  obtain ⟨P, Q, h0, hQ, hP, hd⟩ := ha
  exact ⟨P, Q, h0, fun m hm => hQ m (by omega), fun m hm => hP m (by omega), hd⟩

theorem adm_top (c : ℕ → K) (n j : ℕ) : Adm c n j (n - j) :=
  ⟨W c n j, 1, one_coeff_zero, fun m hm => one_coeff_high _ m hm,
    fun m hm => W_coeff_high c n j m hm, by simp⟩

theorem adm_exists (c : ℕ → K) (n j : ℕ) : ∃ l, Adm c n j l := ⟨n - j, adm_top c n j⟩

/-- `L_{n,j}`: the least admissible bound. -/
noncomputable def L (c : ℕ → K) (n j : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (adm_exists c n j)

theorem L_spec (c : ℕ → K) (n j : ℕ) : Adm c n j (L c n j) :=
  @Nat.find_spec _ (Classical.decPred _) (adm_exists c n j)

theorem L_min {c : ℕ → K} {n j l : ℕ} (h : Adm c n j l) : L c n j ≤ l :=
  @Nat.find_min' _ (Classical.decPred _) (adm_exists c n j) l h

-- Scope: `L` is exactly the least admissible bound (minimality via witnesses).
theorem L_least (c : ℕ → K) (n j l : ℕ) : Adm c n j l ↔ L c n j ≤ l :=
  ⟨L_min, fun h => adm_mono h (L_spec c n j)⟩

-- Scope: `L_{n,j} ∈ [0, n-j]` and `L_{n,n} = 0`.
theorem L_le (c : ℕ → K) (n j : ℕ) : L c n j ≤ n - j := L_min (adm_top c n j)

theorem L_self (c : ℕ → K) (n : ℕ) : L c n n = 0 := by
  have := L_le c n n
  omega

theorem adm_suffix_shorter (c : ℕ → K) {n j l : ℕ} (h : j < n) (ha : Adm c n j l) :
    Adm c n (j + 1) l := by
  obtain ⟨P, Q, h0, hQ, hP, hd⟩ := ha
  have hw : (W c n j).coeff 0 = c (j + 1) := by
    rw [W_succ c h, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, add_zero]
  have h1 : X ∣ Q * W c n j - P := dvd_trans (dvd_pow_self X (by omega)) hd
  rw [X_dvd_iff', Polynomial.coeff_sub, Polynomial.mul_coeff_zero, h0, one_mul,
    hw] at h1
  have hX : X ∣ P - C (c (j + 1)) * Q := by
    rw [X_dvd_iff', Polynomial.coeff_sub, Polynomial.coeff_C_mul, h0]
    linear_combination (-1 : K) * h1
  obtain ⟨P', hP'⟩ := hX
  refine ⟨P', Q, h0, hQ, ?_, ?_⟩
  · intro m hm
    have e1 : (X * P').coeff (m + 1) = P'.coeff m := by rw [Polynomial.coeff_X_mul]
    rw [← e1, ← hP', Polynomial.coeff_sub, Polynomial.coeff_C_mul, hP (m + 1) (by omega),
      hQ (m + 1) (by omega)]
    ring
  · have key : Q * W c n j - P = X * (Q * W c n (j + 1) - P') := by
      rw [W_succ c h]
      linear_combination (-1 : K[X]) * hP'
    have hk : n - j = n - (j + 1) + 1 := by omega
    rw [key, hk, pow_succ'] at hd
    exact (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hd

theorem adm_suffix_longer (c : ℕ → K) {n j l : ℕ} (h : j < n) (ha : Adm c n (j + 1) l) :
    Adm c n j (l + 1) := by
  obtain ⟨P, Q, h0, hQ, hP, hd⟩ := ha
  refine ⟨X * P + C (c (j + 1)) * Q, Q, h0, fun m hm => hQ m (by omega), ?_, ?_⟩
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      hP k (by omega), hQ (k + 1) (by omega)]
    ring
  · have key : Q * W c n j - (X * P + C (c (j + 1)) * Q) = X * (Q * W c n (j + 1) - P) := by
      rw [W_succ c h]; ring
    have hk : n - j = n - (j + 1) + 1 := by omega
    rw [key, hk, pow_succ']
    exact mul_dvd_mul_left X hd

-- Scope: estimate (2), `L_{n,j} - 1 ≤ L_{n,j+1} ≤ L_{n,j}` for `j < n`.
theorem suffix_estimates (c : ℕ → K) {n j : ℕ} (h : j < n) :
    L c n j - 1 ≤ L c n (j + 1) ∧ L c n (j + 1) ≤ L c n j := by
  have h1 : L c n (j + 1) ≤ L c n j := L_min (adm_suffix_shorter c h (L_spec c n j))
  have h2 : L c n j ≤ L c n (j + 1) + 1 := L_min (adm_suffix_longer c h (L_spec c n (j + 1)))
  constructor <;> omega

theorem adm_of_succ (c : ℕ → K) {n j l : ℕ} (h : j ≤ n) (ha : Adm c (n + 1) j l) :
    Adm c n j l := by
  obtain ⟨P, Q, h0, hQ, hP, hd⟩ := ha
  refine ⟨P, Q, h0, hQ, hP, ?_⟩
  have e : Q * W c n j - P
      = (Q * W c (n + 1) j - P) - (Q * C (c (n + 1))) * X ^ (n - j) := by
    rw [W_succ_n c h]; ring
  rw [e]
  exact dvd_sub (dvd_trans (pow_dvd_pow X (by omega)) hd) (dvd_mul_left _ _)

-- Scope: for fixed `j`, `L_{n,j}` is nondecreasing in `n` (for `j ≤ n`).
theorem L_mono_n (c : ℕ → K) {n j : ℕ} (h : j ≤ n) : L c n j ≤ L c (n + 1) j :=
  L_min (adm_of_succ c h (L_spec c (n + 1) j))

theorem shift_dvd (c : ℕ → K) {n j : ℕ} (hj : j ≤ n) {P Q : K[X]}
    (hd : X ^ (n - j) ∣ Q * W c n j - P) : X ^ (n - j) ∣ Q * W c (n + 1) j - P := by
  have e : Q * W c (n + 1) j - P
      = (Q * W c n j - P) + (Q * C (c (n + 1))) * X ^ (n - j) := by
    rw [W_succ_n c hj]; ring
  rw [e]
  exact dvd_add hd (dvd_mul_left _ _)

theorem cancel_unit {Q : K[X]} (h0 : Q.coeff 0 = 1) :
    ∀ (k : ℕ) (F : K[X]), X ^ k ∣ Q * F → X ^ k ∣ F
  | 0, F, _ => by simp
  | k + 1, F, h => by
    have hX : X ∣ F := by
      have : X ∣ Q * F := dvd_trans (dvd_pow_self X (Nat.succ_ne_zero k)) h
      rw [X_dvd_iff', Polynomial.mul_coeff_zero, h0, one_mul] at this
      exact X_dvd_iff'.mpr this
    obtain ⟨G, rfl⟩ := hX
    rw [pow_succ', show Q * (X * G) = X * (Q * G) by ring] at h
    rw [pow_succ']
    exact mul_dvd_mul_left X
      (cancel_unit h0 k G ((mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp h))

theorem coeff_low_of_dvd {f : K[X]} {r : ℕ} (h : X ^ r ∣ f) {N : ℕ} (hN : N < r) :
    f.coeff N = 0 := by
  obtain ⟨g, rfl⟩ := h
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs <;> first | rfl | (exfalso; omega)

theorem coeff_mul_vanish {f g : K[X]} {a b : ℕ} (hf : ∀ m, a ≤ m → f.coeff m = 0)
    (hg : ∀ m, b < m → g.coeff m = 0) (N : ℕ) (hN : a + b ≤ N) :
    (f * g).coeff N = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  by_cases h : a ≤ x.1
  · rw [hf x.1 h, zero_mul]
  · rw [hg x.2 (by omega), mul_zero]

/-- Cross-multiplication bound: leading degrees versus contact order. -/
theorem cross_bound {V P Q P' Q' : K[X]} {l l' r : ℕ}
    (_h0 : Q.coeff 0 = 1) (h0' : Q'.coeff 0 = 1)
    (hQ : ∀ m, l < m → Q.coeff m = 0) (hP : ∀ m, l ≤ m → P.coeff m = 0)
    (hQ' : ∀ m, l' < m → Q'.coeff m = 0) (hP' : ∀ m, l' ≤ m → P'.coeff m = 0)
    (hd : X ^ r ∣ Q * V - P) (hnot : ¬ X ^ (r + 1) ∣ Q * V - P)
    (hd' : X ^ (r + 1) ∣ Q' * V - P') : r < l + l' := by
  have hid : Q' * P - Q * P' = Q * (Q' * V - P') - Q' * (Q * V - P) := by ring
  have hdiv : X ^ r ∣ Q' * P - Q * P' := by
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (Nat.le_succ r)) hd') Q)
      (dvd_mul_of_dvd_right hd Q')
  have hne : Q' * P - Q * P' ≠ 0 := by
    intro hz
    apply hnot
    apply cancel_unit h0' (r + 1)
    have : Q' * (Q * V - P) = Q * (Q' * V - P') := by
      linear_combination (-1 : K[X]) * hz
    rw [this]
    exact dvd_mul_of_dvd_right hd' Q
  by_contra hlt
  apply hne
  ext N
  rw [Polynomial.coeff_zero]
  by_cases hN : N < r
  · exact coeff_low_of_dvd hdiv hN
  · rw [Polynomial.coeff_sub, mul_comm Q' P, mul_comm Q P',
      coeff_mul_vanish hP hQ' N (by omega), coeff_mul_vanish hP' hQ N (by omega), sub_zero]

-- Scope: lower bound at a strict jump, `L_{n+1,j} ≥ n-j+1-L_{n,j}`.
theorem jump_lower (c : ℕ → K) {n j : ℕ} (hj : j ≤ n) (hjump : L c n j < L c (n + 1) j) :
    n - j + 1 ≤ L c n j + L c (n + 1) j := by
  obtain ⟨P, Q, h0, hQ, hP, hd⟩ := L_spec c n j
  obtain ⟨P', Q', h0', hQ', hP', hd'⟩ := L_spec c (n + 1) j
  have hk : n + 1 - j = n - j + 1 := by omega
  rw [hk] at hd'
  have hd0 : X ^ (n - j) ∣ Q * W c (n + 1) j - P := shift_dvd c hj hd
  have hnot : ¬ X ^ (n - j + 1) ∣ Q * W c (n + 1) j - P := by
    intro hx
    have ha : Adm c (n + 1) j (L c n j) := ⟨P, Q, h0, hQ, hP, by rw [hk]; exact hx⟩
    have := L_min ha
    omega
  have := cross_bound h0 h0' hQ hP hQ' hP' hd0 hnot hd'
  omega

theorem split_discrepancy {F : K[X]} {r : ℕ} (h : X ^ r ∣ F) :
    ∃ e : K, X ^ (r + 1) ∣ F - C e * X ^ r := by
  obtain ⟨G, rfl⟩ := h
  have hX : X ∣ G - C (G.coeff 0) := X_dvd_sub_C G
  obtain ⟨H, hH⟩ := hX
  refine ⟨G.coeff 0, H, ?_⟩
  linear_combination (X ^ r) * hH

theorem upper_core {V P Q P' Q' : K[X]} {r : ℕ} {e : K} (h0 : Q.coeff 0 = 1)
    (h0' : Q'.coeff 0 = 1) (he : X ^ (r + 1) ∣ Q * V - P - C e * X ^ r)
    (hcross : P' * Q - P * Q' = C e * X ^ r) : X ^ (r + 1) ∣ Q' * V - P' := by
  have hX : X ∣ Q' - 1 := by
    rw [X_dvd_iff', Polynomial.coeff_sub, one_coeff_zero, h0', sub_self]
  obtain ⟨G, hG⟩ := hX
  have hid : Q * (Q' * V - P')
      = Q' * (Q * V - P - C e * X ^ r) + (X * G) * (C e * X ^ r) := by
    rw [← hG]
    linear_combination (-1 : K[X]) * hcross
  apply cancel_unit h0 (r + 1)
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right he Q') ⟨G * C e, by ring⟩

theorem jump_upper_adm (c : ℕ → K) {n j l d : ℕ} (hj : j ≤ n) (hld : l ≤ d)
    {P Q P' Q' : K[X]} (h0 : Q.coeff 0 = 1) (hQ : ∀ m, l < m → Q.coeff m = 0)
    (hP : ∀ m, l ≤ m → P.coeff m = 0) (hd : X ^ (n - j) ∣ Q * W c n j - P)
    (hQ' : ∀ m, d < m → Q'.coeff m = 0) (hP' : ∀ m, d ≤ m → P'.coeff m = 0)
    (hcross : P' * Q - P * Q' = X ^ (n - j)) : Adm c (n + 1) j d := by
  have hd0 : X ^ (n - j) ∣ Q * W c (n + 1) j - P := shift_dvd c hj hd
  obtain ⟨e, he⟩ := split_discrepancy hd0
  refine ⟨C e * P' + C (1 - e * Q'.coeff 0) * P, C e * Q' + C (1 - e * Q'.coeff 0) * Q,
    ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, h0]; ring
  · intro m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hQ' m hm,
      hQ m (by omega)]
    ring
  · intro m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hP' m hm,
      hP m (by omega)]
    ring
  · have hk : n + 1 - j = n - j + 1 := by omega
    rw [hk]
    refine upper_core h0 ?_ he ?_
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, h0]; ring
    · linear_combination (C e) * hcross

-- Scope: jump rule (3), `L_{n+1,j} = n-j+1-L_{n,j}` at a strict jump.
-- Isolated hypothesis `hsurj` (the paper's Bezout/dimension step): some minimal pair
-- `(P,Q)` at `(n,j)` admits `P', Q'` with `deg P' < d`, `deg Q' ≤ d`,
-- `d = max(l, n-j+1-l)` and `P'Q - PQ' = s^{n-j}`.
theorem jump_rule (c : ℕ → K) {n j : ℕ} (hj : j ≤ n)
    (hjump : L c n j < L c (n + 1) j)
    (hsurj : ∃ P Q : K[X], Q.coeff 0 = 1 ∧ (∀ m, L c n j < m → Q.coeff m = 0) ∧
        (∀ m, L c n j ≤ m → P.coeff m = 0) ∧ X ^ (n - j) ∣ Q * W c n j - P ∧
        ∃ P' Q' : K[X],
          (∀ m, max (L c n j) (n - j + 1 - L c n j) < m → Q'.coeff m = 0) ∧
          (∀ m, max (L c n j) (n - j + 1 - L c n j) ≤ m → P'.coeff m = 0) ∧
          P' * Q - P * Q' = X ^ (n - j)) :
    L c (n + 1) j = n - j + 1 - L c n j := by
  obtain ⟨P, Q, h0, hQ, hP, hd, P', Q', hQ', hP', hcross⟩ := hsurj
  have hadm := jump_upper_adm c hj (le_max_left (L c n j) (n - j + 1 - L c n j))
    h0 hQ hP hd hQ' hP' hcross
  have h1 := L_min hadm
  have h2 := jump_lower c hj hjump
  rcases max_choice (L c n j) (n - j + 1 - L c n j) with hm | hm
  · rw [hm] at h1; omega
  · rw [hm] at h1; omega

#print axioms SuffixLengths.L_least
#print axioms SuffixLengths.L_le
#print axioms SuffixLengths.L_self
#print axioms SuffixLengths.suffix_estimates
#print axioms SuffixLengths.L_mono_n
#print axioms SuffixLengths.jump_lower
#print axioms SuffixLengths.jump_rule

end SuffixLengths
