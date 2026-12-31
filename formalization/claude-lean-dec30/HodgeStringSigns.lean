import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
Section 11 ("Calculation on one Lefschetz string"), combinatorial core.

We prove, for all lengths `a ≤ l` and all `k`:
* the string-sum identity
  `∑_{r=0}^a C(l-r, a-r) C(k+a+r, r) = C(l+k+a+1, a)`
  (the coefficient of `T^a` in `(1+T)^{e+a+1}` with `e = l+k`);
* the closed form of the ratio
  `s_a = (-1)^a C(k+a,a)/C(l,a) * ∑_r ...  = (-1)^a C(k+a,a) C(l+k+a+1,a) / C(l,a)`;
* the exceptional position `s_0 = 1`;
* the dominance/sign condition `(-1)^a (s_a - 1) > 0` for `1 ≤ a ≤ l`,
  coming from `C(l,a) < C(k+a,a) * C(l+k+a+1,a)`.

The hypothesis `a ≤ l` is the explicit form of the manuscript's assumption
`l > n ≥ 2i ≥ a`, which guarantees all binomial denominators `C(l,a)` are nonzero.
Not formalized: the forward-difference identity `h^e U_a = D L^{k+a} v_a`
and the cohomological/Hodge-theoretic parts.
-/

namespace HodgeStringSigns

open Finset

/-- Reindexed string sum with `l = d + a`, `m = k + a`. -/
def F (m d a : ℕ) : ℕ :=
  ∑ r ∈ range (a + 1), Nat.choose (d + (a - r)) d * Nat.choose (m + r) m

lemma F_zero_left (m a : ℕ) :
    F m 0 a = ∑ r ∈ range (a + 1), Nat.choose (m + r) m := by
  simp [F]

lemma hockey (m a : ℕ) :
    ∑ r ∈ range (a + 1), Nat.choose (m + r) m = Nat.choose (a + m + 1) (m + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : a + 1 + m + 1 = a + m + 1 + 1 := by ring
    have e2 : m + (a + 1) = a + m + 1 := by ring
    rw [e1, Nat.choose_succ_succ' (a + m + 1) m, e2]
    ring

lemma F_zero_right (m d : ℕ) : F m d 0 = 1 := by
  simp [F]

lemma F_step (m d a : ℕ) : F m (d + 1) (a + 1) = F m d (a + 1) + F m (d + 1) a := by
  unfold F
  rw [Finset.sum_range_succ _ (a + 1), Finset.sum_range_succ _ (a + 1)]
  simp only [Nat.sub_self, add_zero, Nat.choose_self, one_mul]
  have h : ∀ r ∈ range (a + 1),
      Nat.choose (d + 1 + (a + 1 - r)) (d + 1) * Nat.choose (m + r) m
        = Nat.choose (d + (a + 1 - r)) d * Nat.choose (m + r) m
          + Nat.choose (d + 1 + (a - r)) (d + 1) * Nat.choose (m + r) m := by
    intro r hr
    have hr' : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have e1 : d + 1 + (a + 1 - r) = (d + (a + 1 - r)) + 1 := by omega
    have e2 : d + 1 + (a - r) = d + (a + 1 - r) := by omega
    rw [e1, Nat.choose_succ_succ' (d + (a + 1 - r)) d, e2]
    ring
  have hs : (∑ r ∈ range (a + 1),
      Nat.choose (d + 1 + (a + 1 - r)) (d + 1) * Nat.choose (m + r) m)
      = ∑ r ∈ range (a + 1),
        (Nat.choose (d + (a + 1 - r)) d * Nat.choose (m + r) m
          + Nat.choose (d + 1 + (a - r)) (d + 1) * Nat.choose (m + r) m) :=
    Finset.sum_congr rfl h
  rw [hs, Finset.sum_add_distrib]
  ring

lemma F_eq (m : ℕ) : ∀ d a, F m d a = Nat.choose (d + a + m + 1) (d + m + 1) := by
  intro d
  induction d with
  | zero =>
    intro a
    rw [F_zero_left, hockey]
    simp
  | succ d ihd =>
    intro a
    induction a with
    | zero =>
      rw [F_zero_right]
      simp
    | succ a iha =>
      rw [F_step, ihd (a + 1), iha]
      have e1 : d + (a + 1) + m + 1 = d + a + m + 2 := by ring
      have e2 : d + 1 + a + m + 1 = d + a + m + 2 := by ring
      have e4 : d + 1 + (a + 1) + m + 1 = d + a + m + 2 + 1 := by ring
      have e3 : d + 1 + m + 1 = d + m + 1 + 1 := by ring
      rw [e1, e2, e4, e3]
      exact (Nat.choose_succ_succ' (d + a + m + 2) (d + m + 1)).symm

-- Scope: the string-sum identity of Section 11 (coefficient of T^a in (1+T)^(l+k+a+1)),
-- valid for all lengths a ≤ l.
theorem string_sum (l k a : ℕ) (h : a ≤ l) :
    ∑ r ∈ range (a + 1), Nat.choose (l - r) (a - r) * Nat.choose (k + a + r) r
      = Nat.choose (l + k + a + 1) a := by
  obtain ⟨d, rfl⟩ : ∃ d, l = d + a := ⟨l - a, by omega⟩
  have hF := F_eq (k + a) d a
  unfold F at hF
  have lhs : ∑ r ∈ range (a + 1), Nat.choose (d + a - r) (a - r) * Nat.choose (k + a + r) r
      = ∑ r ∈ range (a + 1), Nat.choose (d + (a - r)) d * Nat.choose (k + a + r) (k + a) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have e1 : d + a - r = d + (a - r) := by omega
    have s1 : Nat.choose (d + (a - r)) (a - r) = Nat.choose (d + (a - r)) d :=
      (@Nat.choose_symm_add d (a - r)).symm
    have s2 : Nat.choose (k + a + r) r = Nat.choose (k + a + r) (k + a) :=
      (@Nat.choose_symm_add (k + a) r).symm
    rw [e1, s1, s2]
  have e2 : d + a + (k + a) + 1 = (d + (k + a) + 1) + a := by ring
  have e3 : d + a + k + a + 1 = (d + (k + a) + 1) + a := by ring
  rw [lhs, hF, e2, e3, Nat.choose_symm_add]

/-- The ratio `s_a` of Section 11. -/
def s (k l a : ℕ) : ℚ :=
  (-1) ^ a * (Nat.choose (k + a) a : ℚ) / (Nat.choose l a : ℚ) *
    ∑ r ∈ range (a + 1), ((Nat.choose (l - r) (a - r) : ℚ) * (Nat.choose (k + a + r) r : ℚ))

-- Scope: closed form of the ratio s_a for a ≤ l.
theorem s_closed (k l a : ℕ) (h : a ≤ l) :
    s k l a = (-1) ^ a *
      (((Nat.choose (k + a) a * Nat.choose (l + k + a + 1) a : ℕ) : ℚ) / (Nat.choose l a : ℚ)) := by
  unfold s
  have hsum : (∑ r ∈ range (a + 1),
      ((Nat.choose (l - r) (a - r) : ℚ) * (Nat.choose (k + a + r) r : ℚ)))
      = ((Nat.choose (l + k + a + 1) a : ℕ) : ℚ) := by
    exact_mod_cast (congrArg (Nat.cast : ℕ → ℚ) (string_sum l k a h))
  rw [hsum]
  push_cast
  ring

-- Scope: the exceptional position a = 0.
theorem s_zero (k l : ℕ) : s k l 0 = 1 := by
  simp [s]

lemma dom (k l a : ℕ) (ha : 1 ≤ a) (hal : a ≤ l) :
    Nat.choose l a < Nat.choose (k + a) a * Nat.choose (l + k + a + 1) a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have h1 : Nat.choose (l + 1) (b + 1) = Nat.choose l b + Nat.choose l (b + 1) :=
    Nat.choose_succ_succ' l b
  have h2 : 0 < Nat.choose l b := Nat.choose_pos (by omega)
  have h3 : Nat.choose (l + 1) (b + 1) ≤ Nat.choose (l + k + (b + 1) + 1) (b + 1) :=
    Nat.choose_le_choose (b + 1) (by omega)
  have h4 : 1 ≤ Nat.choose (k + (b + 1)) (b + 1) := Nat.choose_pos (by omega)
  have h5 : Nat.choose (l + k + (b + 1) + 1) (b + 1)
      ≤ Nat.choose (k + (b + 1)) (b + 1) * Nat.choose (l + k + (b + 1) + 1) (b + 1) := by
    nlinarith [h4]
  linarith

-- Scope: the nonzero sign / dominance condition (-1)^a (s_a - 1) > 0 for 1 ≤ a ≤ l.
theorem sign_pos (k l a : ℕ) (ha : 1 ≤ a) (hal : a ≤ l) :
    0 < (-1 : ℚ) ^ a * (s k l a - 1) := by
  rw [s_closed k l a hal]
  have hc : (0 : ℚ) < (Nat.choose l a : ℚ) := by exact_mod_cast Nat.choose_pos hal
  have hN : (Nat.choose l a : ℚ)
      < ((Nat.choose (k + a) a * Nat.choose (l + k + a + 1) a : ℕ) : ℚ) := by
    exact_mod_cast dom k l a ha hal
  have hq : 1 < ((Nat.choose (k + a) a * Nat.choose (l + k + a + 1) a : ℕ) : ℚ)
      / (Nat.choose l a : ℚ) := (one_lt_div hc).mpr hN
  rcases neg_one_pow_eq_or ℚ a with h | h <;> rw [h] <;> linarith

end HodgeStringSigns

#print axioms HodgeStringSigns.string_sum
#print axioms HodgeStringSigns.s_closed
#print axioms HodgeStringSigns.s_zero
#print axioms HodgeStringSigns.sign_pos
