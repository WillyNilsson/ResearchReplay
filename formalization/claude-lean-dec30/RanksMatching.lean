import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RanksMatching

This file checks, by finite exact arithmetic, the trace computation behind
the "exact excess" formula.

* There are `n` copies. At one place there are `k` independent matchings on
  two slots, so a matching configuration is a function `Fin k → Bool`.
* The alternating projection with bits `p q` sends `m i ↦ m i xor p xor q`.
* The projected trace is the average over `p, q`. Each term is
  `(-1)^(p+q) * #fixed * n^(4-p-q)`.

We prove the following.
* `trace k n = 2^(k-1) * n^2 (n^2+1) / 2` for `k = 1` and for `k = 2`.
* This agrees with the symmetric and exterior multiplicities. Here
  `d = (dim Sym² U)^2 + (dim Λ² U)^2 = n²(n²+1)/2`, `trace 2 n = 2 d` and
  `trace 1 n = d`.
* The excess summed over three places is `3 n²(n²+1)/2`.

The representation-theoretic identification of these traces with
dimensions of invariant spaces is not formalized. Only the combinatorial
and arithmetic content is.
-/

namespace RanksMatching

/-- Number of matching configurations fixed by `m i ↦ m i xor p xor q`. -/
def fixedCount (k : ℕ) (p q : Bool) : ℕ :=
  ((Finset.univ : Finset (Fin k → Bool)).filter
    (fun m => ∀ i, m i = xor (m i) (xor p q))).card

/-- Projected (averaged, signed) trace. -/
def trace (k n : ℕ) : ℚ :=
  (1 / 4) * ∑ p : Bool, ∑ q : Bool,
    (-1 : ℚ) ^ (p.toNat + q.toNat) * (fixedCount k p q : ℚ) *
      (n : ℚ) ^ (4 - p.toNat - q.toNat)

lemma fixedCount_eq (k : ℕ) (hk : 0 < k) (p q : Bool) :
    fixedCount k p q = if xor p q then 0 else 2 ^ k := by
  unfold fixedCount
  cases h : xor p q
  · simp
  · simp only [↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _ hm
    have h0 := hm ⟨0, hk⟩
    cases hb : m ⟨0, hk⟩ <;> simp [hb] at h0

theorem trace_eq (k n : ℕ) (hk : 0 < k) :
    trace k n = 2 ^ k * (n : ℚ) ^ 2 * ((n : ℚ) ^ 2 + 1) / 4 := by
  have h : ∀ p q, (fixedCount k p q : ℚ) = if xor p q then 0 else 2 ^ k := by
    intro p q
    rw [fixedCount_eq k hk p q]
    split_ifs <;> simp
  unfold trace
  simp only [Fintype.sum_bool, h]
  norm_num <;> ring

-- Scope: projected trace for k = 1 or 2 matchings equals 2^(k-1) n²(n²+1)/2.
theorem trace_formula (k n : ℕ) (hk : k = 1 ∨ k = 2) :
    trace k n = 2 ^ (k - 1) * ((n : ℚ) ^ 2 * ((n : ℚ) ^ 2 + 1) / 2) := by
  rcases hk with rfl | rfl
  · rw [trace_eq 1 n (by norm_num)]; ring
  · rw [trace_eq 2 n (by norm_num)]; ring

lemma cast_choose_two (n : ℕ) : ((n.choose 2 : ℕ) : ℚ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [h, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

/-- dim Sym² U for U = ℚ^n. -/
def symDim (n : ℕ) : ℕ := (n + 1).choose 2

/-- dim Λ² U for U = ℚ^n. -/
def extDim (n : ℕ) : ℕ := n.choose 2

/-- d = (dim Sym² U)^2 + (dim Λ² U)^2. -/
def dval (n : ℕ) : ℚ := (symDim n : ℚ) ^ 2 + (extDim n : ℚ) ^ 2

theorem dval_eq (n : ℕ) : dval n = (n : ℚ) ^ 2 * ((n : ℚ) ^ 2 + 1) / 2 := by
  unfold dval symDim extDim
  rw [cast_choose_two, cast_choose_two]
  push_cast
  ring

/-- Dimension check of Λ²(R ⊗ U) = Λ²R ⊗ Sym²U ⊕ Sym²R ⊗ Λ²U. -/
theorem ext_square_split (r n : ℕ) :
    (((r * n).choose 2 : ℕ) : ℚ) =
      ((r.choose 2 : ℕ) : ℚ) * (symDim n : ℚ) +
        (((r + 1).choose 2 : ℕ) : ℚ) * (extDim n : ℚ) := by
  unfold symDim extDim
  simp only [cast_choose_two]
  push_cast
  ring

-- Scope: the k = 2 trace is the full invariant multiplicity 2d.
theorem trace_two_eq (n : ℕ) : trace 2 n = 2 * dval n := by
  rw [trace_formula 2 n (Or.inr rfl), dval_eq]; norm_num

-- Scope: the k = 1 trace is the divisor (GL-invariant) multiplicity d.
theorem trace_one_eq (n : ℕ) : trace 1 n = dval n := by
  rw [trace_formula 1 n (Or.inl rfl), dval_eq]; norm_num

-- Scope: excess summed over three places equals 3 n²(n²+1)/2.
theorem excess_three_places (n : ℕ) :
    3 * (trace 2 n - trace 1 n) = 3 * (n : ℚ) ^ 2 * ((n : ℚ) ^ 2 + 1) / 2 := by
  rw [trace_two_eq, trace_one_eq, dval_eq]; ring

#print axioms RanksMatching.trace_formula
#print axioms RanksMatching.dval_eq
#print axioms RanksMatching.ext_square_split
#print axioms RanksMatching.trace_two_eq
#print axioms RanksMatching.trace_one_eq
#print axioms RanksMatching.excess_three_places

end RanksMatching
