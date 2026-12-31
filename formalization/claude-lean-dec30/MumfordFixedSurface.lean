import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# MumfordFixedSurface

Formalized numerical parts of the degree-at-most-12 monodromy check.

* Part A: the numerical deductions `e = 12`, `b₂ = 14`, `tr(δ|H²) = -1` and
  `dim V_w = 4`. The geometric inputs are explicit integer hypotheses:
  q = p_g = 1, K² = 0, Noether, Poincaré duality, three isolated fixed points
  of index one, traces -1 on H¹ and H³, trace of δ² equal to trace of δ
  (δ² = δ⁻¹ on a rational representation), and the averaging formula.
* Part B: integral 2×2 matrices with det = 1. Using the trace recurrence
  `A^(n+1) = u(n+1) A - u(n) I` with `u(n+2) = r u(n+1) - u(n)`, we show that
  an element of nontrivial finite order has order in {2,3,4,6}. Traces
  r = -2,-1,0,1,2 are handled case by case, including the unipotent cases
  r = ±2. The case |r| ≥ 3 is also handled: the recurrence then grows strictly
  in absolute value. Hence no eigenvalue or trace hypothesis is needed.
* Part C: the genus bound 198 from the Riemann–Hurwitz inequality. The
  inputs are: degree ≤ 12 over P¹, branch points ⊆ {0,∞} ∪ (≤ 4·9 finite
  points). The same inequality over an elliptic base gives 210. The count of
  the four products of critical values is an explicit hypothesis.
-/

namespace MumfordFixedSurface

/-! ## Part A: numerical deductions -/

-- Scope: integer deductions of e = 12, b₂ = 14, trace on H² = -1, rank = 4,
-- from the listed hypotheses (geometric input isolated as equations).
theorem numerical_deductions
    (q pg K2 chi e b0 b1 b2 b3 b4 : ℤ) (t0 t1 t2 t3 t4 tsq nfix rank : ℤ)
    (hq : q = 1) (hpg : pg = 1) (hK : K2 = 0)
    (hchi : chi = 1 - q + pg) (hNoether : 12 * chi = K2 + e)
    (hb0 : b0 = 1) (hb4 : b4 = 1) (hb1 : b1 = 2 * q) (hb3 : b3 = b1)
    (he : e = b0 - b1 + b2 - b3 + b4)
    (ht0 : t0 = 1) (ht4 : t4 = 1) (ht1 : t1 = -1) (ht3 : t3 = -1)
    (hfix : nfix = 3) (hLef : nfix = t0 - t1 + t2 - t3 + t4)
    (htsq : tsq = t2) (havg : 3 * rank = b2 + t2 + tsq) :
    e = 12 ∧ b2 = 14 ∧ t2 = -1 ∧ rank = 4 := by
  omega

/-! ## Part B: finite order elements of SL₂(ℤ) -/

structure M2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def mmul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def mone : M2 := ⟨1, 0, 0, 1⟩

def mpow (X : M2) : ℕ → M2
  | 0 => mone
  | n + 1 => mmul (mpow X n) X

def det (X : M2) : ℤ := X.a * X.d - X.b * X.c

/-- The trace recurrence sequence: u 0 = 0, u 1 = 1, u (n+2) = r u(n+1) - u n. -/
def u (r : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => r * u r (n + 1) - u r n

theorem mpow_formula (a b c d r : ℤ) (hr : a + d = r) (hdet : a * d - b * c = 1)
    (n : ℕ) :
    mpow ⟨a, b, c, d⟩ (n + 1) =
      ⟨u r (n + 1) * a - u r n, u r (n + 1) * b, u r (n + 1) * c,
       u r (n + 1) * d - u r n⟩ := by
  induction n with
  | zero =>
    have h1 : u r 1 = 1 := rfl
    have h0 : u r 0 = 0 := rfl
    show mmul mone ⟨a, b, c, d⟩ =
      ⟨u r 1 * a - u r 0, u r 1 * b, u r 1 * c, u r 1 * d - u r 0⟩
    rw [h1, h0]
    simp only [mmul, mone, M2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  | succ k ih =>
    have hp : mpow ⟨a, b, c, d⟩ (k + 1 + 1)
        = mmul (mpow ⟨a, b, c, d⟩ (k + 1)) ⟨a, b, c, d⟩ := rfl
    have hu : u r (k + 1 + 1) = r * u r (k + 1) - u r k := rfl
    rw [hp, ih, hu]
    simp only [mmul, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-u r (k + 1)) * hdet + (u r (k + 1) * a) * hr
    · linear_combination (u r (k + 1) * b) * hr
    · linear_combination (u r (k + 1) * c) * hr
    · linear_combination (-u r (k + 1)) * hdet + (u r (k + 1) * d) * hr

theorem trace_cond (a b c d r : ℤ) (hr : a + d = r) (hdet : a * d - b * c = 1) (m : ℕ)
    (h : mpow ⟨a, b, c, d⟩ (m + 1) = mone) : u r (m + 1) * r - 2 * u r m = 2 := by
  rw [mpow_formula a b c d r hr hdet m] at h
  simp only [mone, M2.mk.injEq] at h
  obtain ⟨h1, -, -, h4⟩ := h
  linear_combination h1 + h4 - u r (m + 1) * hr

theorem struct_cond (a b c d r : ℤ) (hr : a + d = r) (hdet : a * d - b * c = 1) (m : ℕ)
    (h : mpow ⟨a, b, c, d⟩ (m + 1) = mone) (hu : u r (m + 1) ≠ 0) :
    b = 0 ∧ c = 0 ∧ a = d := by
  rw [mpow_formula a b c d r hr hdet m] at h
  simp only [mone, M2.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hu
    · exact h
  · rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hu
    · exact h
  · have hm : u r (m + 1) * (a - d) = 0 := by linear_combination h1 - h4
    rcases mul_eq_zero.mp hm with h | h
    · exact absurd h hu
    · linarith

theorem u_two (n : ℕ) : u 2 n = (n : ℤ) := by
  have key : ∀ k : ℕ, u 2 k = (k : ℤ) ∧ u 2 (k + 1) = (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero => exact ⟨by norm_num [u], by norm_num [u]⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [ih.2, Nat.cast_add, Nat.cast_one]
      · have hrec : u 2 (k + 1 + 1) = 2 * u 2 (k + 1) - u 2 k := rfl
        rw [hrec, ih.2, ih.1, Nat.cast_add, Nat.cast_one]
        ring
  exact (key n).1

theorem u_neg_two (n : ℕ) : u (-2) n = (-1 : ℤ) ^ (n + 1) * (n : ℤ) := by
  have key : ∀ k : ℕ, u (-2) k = (-1 : ℤ) ^ (k + 1) * (k : ℤ) ∧
      u (-2) (k + 1) = (-1 : ℤ) ^ (k + 1 + 1) * ((k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by norm_num [u], by norm_num [u]⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [ih.2, Nat.cast_add, Nat.cast_one]
      · have hrec : u (-2) (k + 1 + 1) = -2 * u (-2) (k + 1) - u (-2) k := rfl
        rw [hrec, ih.2, ih.1, Nat.cast_add, Nat.cast_one]
        ring
  exact (key n).1

theorem u_abs_grow (r : ℤ) (hr : 3 ≤ |r|) (n : ℕ) : |u r n| < |u r (n + 1)| := by
  have key : ∀ k : ℕ, |u r k| < |u r (k + 1)| ∧ |u r (k + 1)| < |u r (k + 1 + 1)| := by
    intro k
    induction k with
    | zero =>
      have h0 : u r 0 = 0 := rfl
      have h1 : u r (0 + 1) = 1 := rfl
      have h2 : u r (0 + 1 + 1) = r * u r (0 + 1) - u r 0 := rfl
      rw [h2, h1, h0]
      refine ⟨by norm_num, ?_⟩
      rw [mul_one, sub_zero, abs_one]
      linarith
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h2 : u r (k + 1 + 1 + 1) = r * u r (k + 1 + 1) - u r (k + 1) := rfl
      rw [h2]
      have t1 : |r * u r (k + 1 + 1)| - |u r (k + 1)| ≤
          |r * u r (k + 1 + 1) - u r (k + 1)| := abs_sub_abs_le_abs_sub _ _
      rw [abs_mul] at t1
      have t2 : 3 * |u r (k + 1 + 1)| ≤ |r| * |u r (k + 1 + 1)| :=
        mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      have t3 := ih.2
      have t4 : 0 ≤ |u r (k + 1)| := abs_nonneg _
      linarith
  exact (key n).1

theorem order_case_two (a b c d : ℤ) (n : ℕ) (hr : a + d = 2)
    (hdet : a * d - b * c = 1) (hn : 0 < n) (hpow : mpow ⟨a, b, c, d⟩ n = mone)
    (hX : (⟨a, b, c, d⟩ : M2) ≠ mone) : False := by
  cases n with
  | zero => omega
  | succ m =>
    have hu : u 2 (m + 1) ≠ 0 := by rw [u_two]; omega
    obtain ⟨hb, hc, had⟩ := struct_cond a b c d 2 hr hdet m hpow hu
    have ha : a = 1 := by omega
    have hd : d = 1 := by omega
    subst ha hd hb hc
    exact hX rfl

theorem order_case_neg_two (a b c d : ℤ) (n : ℕ) (hr : a + d = -2)
    (hdet : a * d - b * c = 1) (hn : 0 < n) (hpow : mpow ⟨a, b, c, d⟩ n = mone)
    (hmin : ∀ m, 0 < m → m < n → mpow ⟨a, b, c, d⟩ m ≠ mone) : n = 2 := by
  cases n with
  | zero => omega
  | succ m =>
    have hu : u (-2) (m + 1) ≠ 0 := by
      rw [u_neg_two]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)
    obtain ⟨hb, hc, had⟩ := struct_cond a b c d (-2) hr hdet m hpow hu
    have h2 : mpow (⟨a, b, c, d⟩ : M2) 2 = mone := by
      have ha : a = -1 := by omega
      have hd : d = -1 := by omega
      subst ha hd hb hc
      show mmul (mmul mone ⟨-1, 0, 0, -1⟩) ⟨-1, 0, 0, -1⟩ = mone
      norm_num [mmul, mone, M2.mk.injEq]
    have hle : m + 1 ≤ 2 := by
      by_contra hlt
      exact hmin 2 (by norm_num) (by omega) h2
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact absurd (trace_cond a b c d (-2) hr hdet 0 hpow) (by decide)
    · rfl

theorem order_case_neg_one (a b c d : ℤ) (n : ℕ) (hr : a + d = -1)
    (hdet : a * d - b * c = 1) (hn : 0 < n) (hpow : mpow ⟨a, b, c, d⟩ n = mone)
    (hmin : ∀ m, 0 < m → m < n → mpow ⟨a, b, c, d⟩ m ≠ mone) : n = 3 := by
  have hk : mpow (⟨a, b, c, d⟩ : M2) (2 + 1) = mone := by
    rw [mpow_formula a b c d (-1) hr hdet 2]
    have e1 : u (-1) (2 + 1) = 0 := by decide
    have e0 : u (-1) 2 = -1 := by decide
    rw [e1, e0]
    simp only [mone, M2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hle : n ≤ 3 := by
    by_contra hlt
    exact hmin (2 + 1) (by norm_num) (by omega) hk
  interval_cases n
  · exact absurd (trace_cond a b c d (-1) hr hdet 0 hpow) (by decide)
  · exact absurd (trace_cond a b c d (-1) hr hdet 1 hpow) (by decide)
  · rfl

theorem order_case_zero (a b c d : ℤ) (n : ℕ) (hr : a + d = 0)
    (hdet : a * d - b * c = 1) (hn : 0 < n) (hpow : mpow ⟨a, b, c, d⟩ n = mone)
    (hmin : ∀ m, 0 < m → m < n → mpow ⟨a, b, c, d⟩ m ≠ mone) : n = 4 := by
  have hk : mpow (⟨a, b, c, d⟩ : M2) (3 + 1) = mone := by
    rw [mpow_formula a b c d 0 hr hdet 3]
    have e1 : u 0 (3 + 1) = 0 := by decide
    have e0 : u 0 3 = -1 := by decide
    rw [e1, e0]
    simp only [mone, M2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hle : n ≤ 4 := by
    by_contra hlt
    exact hmin (3 + 1) (by norm_num) (by omega) hk
  interval_cases n
  · exact absurd (trace_cond a b c d 0 hr hdet 0 hpow) (by decide)
  · exact absurd (trace_cond a b c d 0 hr hdet 1 hpow) (by decide)
  · exact absurd (trace_cond a b c d 0 hr hdet 2 hpow) (by decide)
  · rfl

theorem order_case_one (a b c d : ℤ) (n : ℕ) (hr : a + d = 1)
    (hdet : a * d - b * c = 1) (hn : 0 < n) (hpow : mpow ⟨a, b, c, d⟩ n = mone)
    (hmin : ∀ m, 0 < m → m < n → mpow ⟨a, b, c, d⟩ m ≠ mone) : n = 6 := by
  have hk : mpow (⟨a, b, c, d⟩ : M2) (5 + 1) = mone := by
    rw [mpow_formula a b c d 1 hr hdet 5]
    have e1 : u 1 (5 + 1) = 0 := by decide
    have e0 : u 1 5 = -1 := by decide
    rw [e1, e0]
    simp only [mone, M2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hle : n ≤ 6 := by
    by_contra hlt
    exact hmin (5 + 1) (by norm_num) (by omega) hk
  interval_cases n
  · exact absurd (trace_cond a b c d 1 hr hdet 0 hpow) (by decide)
  · exact absurd (trace_cond a b c d 1 hr hdet 1 hpow) (by decide)
  · exact absurd (trace_cond a b c d 1 hr hdet 2 hpow) (by decide)
  · exact absurd (trace_cond a b c d 1 hr hdet 3 hpow) (by decide)
  · exact absurd (trace_cond a b c d 1 hr hdet 4 hpow) (by decide)
  · rfl

theorem order_case_big (a b c d : ℤ) (n : ℕ) (hr3 : 3 ≤ |a + d|)
    (hdet : a * d - b * c = 1) (hn : 0 < n) (hpow : mpow ⟨a, b, c, d⟩ n = mone) :
    False := by
  cases n with
  | zero => omega
  | succ m =>
    have hu : u (a + d) (m + 1) ≠ 0 :=
      abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) (u_abs_grow (a + d) hr3 m))
    obtain ⟨hb, hc, had⟩ := struct_cond a b c d (a + d) rfl hdet m hpow hu
    subst hb hc
    rw [had] at hdet hr3
    rcases abs_cases (d + d) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hr3 <;> nlinarith

-- Scope: every integral 2×2 matrix with det = 1 and nontrivial finite order n
-- (n minimal positive with Xⁿ = I, X ≠ I) has n ∈ {2,3,4,6}. Proved via the
-- trace recurrence, with traces ±2 (unipotent/scalar) and |trace| ≥ 3 handled.
theorem finite_order_SL2Z (X : M2) (n : ℕ) (hdet : det X = 1) (hn : 0 < n)
    (hpow : mpow X n = mone) (hmin : ∀ m, 0 < m → m < n → mpow X m ≠ mone)
    (hX : X ≠ mone) : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  obtain ⟨a, b, c, d⟩ := X
  have hdet' : a * d - b * c = 1 := hdet
  rcases (show a + d ≤ -3 ∨ a + d = -2 ∨ a + d = -1 ∨ a + d = 0 ∨ a + d = 1 ∨
      a + d = 2 ∨ 3 ≤ a + d by omega) with h | h | h | h | h | h | h
  · exact (order_case_big a b c d n (le_trans (by linarith) (neg_le_abs (a + d)))
      hdet' hn hpow).elim
  · left; exact order_case_neg_two a b c d n h hdet' hn hpow hmin
  · right; left; exact order_case_neg_one a b c d n h hdet' hn hpow hmin
  · right; right; left; exact order_case_zero a b c d n h hdet' hn hpow hmin
  · right; right; right; exact order_case_one a b c d n h hdet' hn hpow hmin
  · exact (order_case_two a b c d n h hdet' hn hpow hX).elim
  · exact (order_case_big a b c d n (le_trans h (le_abs_self _)) hdet' hn hpow).elim

/-! ## Part C: genus bounds from Riemann–Hurwitz -/

-- Scope: the Riemann–Hurwitz inequality 2g-2 ≤ d(2·0-2) + B(d-1) for a cover
-- of P¹ of degree 1 ≤ d ≤ 12. The branch set is ⊆ {0,∞} ∪ (finite points).
-- There are ≤ 9·P finite points, with P ≤ 4 products of critical values
-- (hypothesis). Then g ≤ 198.
theorem genus_bound_rational (g d B Bfin P : ℤ) (hP : P ≤ 4) (hfin : Bfin ≤ 9 * P)
    (hB : B ≤ Bfin + 2) (hd1 : 1 ≤ d) (hd : d ≤ 12)
    (hRH : 2 * g - 2 ≤ d * (2 * 0 - 2) + B * (d - 1)) : g ≤ 198 := by
  have hB38 : B ≤ 38 := by linarith
  have hprod : 0 ≤ (38 - B) * (d - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

-- Scope: the same inequality over a genus-one (elliptic) base with the same
-- branch-count bound only gives g ≤ 210 (not 198).
theorem genus_bound_elliptic (g d B Bfin P : ℤ) (hP : P ≤ 4) (hfin : Bfin ≤ 9 * P)
    (hB : B ≤ Bfin + 2) (hd1 : 1 ≤ d) (hd : d ≤ 12)
    (hRH : 2 * g - 2 ≤ d * (2 * 1 - 2) + B * (d - 1)) : g ≤ 210 := by
  have hB38 : B ≤ 38 := by linarith
  have hprod : 0 ≤ (38 - B) * (d - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

end MumfordFixedSurface

#print axioms MumfordFixedSurface.numerical_deductions
#print axioms MumfordFixedSurface.finite_order_SL2Z
#print axioms MumfordFixedSurface.genus_bound_rational
#print axioms MumfordFixedSurface.genus_bound_elliptic
