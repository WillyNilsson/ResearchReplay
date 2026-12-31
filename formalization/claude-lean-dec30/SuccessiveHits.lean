-- Module: SuccessiveHits
-- Formalizes the combinatorial fact used in both manuscripts: two successive
-- families of m and n intervals have at most m + n - 1 intersecting pairs.
-- From this follows the weighted small-block bound 2 * (1 + n / m).
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SuccessiveHits

/-- Pairs `(i, j)` whose intervals `[lo i, hi i]` and `[lo' j, hi' j]` meet. -/
def intersecting {m n : ℕ} (lo hi : Fin m → ℕ) (lo' hi' : Fin n → ℕ) :
    Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun p => lo p.1 ≤ hi' p.2 ∧ lo' p.2 ≤ hi p.1)

-- Scope: two strictly ordered families of natural-number intervals, indexed by
-- `Fin m` and `Fin n`, with `hi i < lo j` whenever `i < j`. The number of
-- intersecting pairs is at most `m + n - 1`, using truncated subtraction, so the
-- empty cases are included. Nonemptiness (`lo ≤ hi`) is not needed, which makes
-- this statement slightly stronger than the manuscripts' version.
theorem card_intersecting_le {m n : ℕ} (lo hi : Fin m → ℕ) (lo' hi' : Fin n → ℕ)
    (h1 : ∀ i j : Fin m, i < j → hi i < lo j)
    (h2 : ∀ i j : Fin n, i < j → hi' i < lo' j) :
    (intersecting lo hi lo' hi').card ≤ m + n - 1 := by
  have hmap : ∀ p ∈ intersecting lo hi lo' hi',
      (fun p : Fin m × Fin n => p.1.val + p.2.val) p ∈ Finset.range (m + n - 1) := by
    intro p _
    rw [Finset.mem_range]
    have := p.1.isLt
    have := p.2.isLt
    show p.1.val + p.2.val < m + n - 1
    omega
  have hinj : Set.InjOn (fun p : Fin m × Fin n => p.1.val + p.2.val)
      (intersecting lo hi lo' hi' : Set (Fin m × Fin n)) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, intersecting, Finset.mem_filter] at hp hq
    have hpq' : p.1.val + p.2.val = q.1.val + q.2.val := hpq
    obtain ⟨_, hp1, hp2⟩ := hp
    obtain ⟨_, hq1, hq2⟩ := hq
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · have hv := Fin.lt_iff_val_lt_val.mp h
      have hh : q.2 < p.2 := by
        rw [Fin.lt_iff_val_lt_val]; omega
      have a1 := h1 _ _ h
      have a2 := h2 _ _ hh
      omega
    · have hv := congrArg Fin.val h
      exact Prod.ext h (Fin.ext (by omega))
    · have hv := Fin.lt_iff_val_lt_val.mp h
      have hh : p.2 < q.2 := by
        rw [Fin.lt_iff_val_lt_val]; omega
      have a1 := h1 _ _ h
      have a2 := h2 _ _ hh
      omega
  have key := Finset.card_le_card_of_injOn
    (fun p : Fin m × Fin n => p.1.val + p.2.val) (fun p hp => hmap p hp) hinj
  rw [Finset.card_range] at key
  exact key

-- Scope: the weighted small-block bound. Each intersecting pair contributes a
-- weight at most `2 / m`, with `m > 0`. Then the total weight over intersecting
-- pairs is at most `2 * (1 + n / m)`.
theorem weighted_bound {m n : ℕ} (lo hi : Fin m → ℕ) (lo' hi' : Fin n → ℕ)
    (h1 : ∀ i j : Fin m, i < j → hi i < lo j)
    (h2 : ∀ i j : Fin n, i < j → hi' i < lo' j)
    (hm : 0 < m) (w : Fin m × Fin n → ℝ)
    (hw : ∀ p ∈ intersecting lo hi lo' hi', w p ≤ 2 / m) :
    ∑ p ∈ intersecting lo hi lo' hi', w p ≤ 2 * (1 + (n : ℝ) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : (0 : ℝ) ≤ 2 / m := le_of_lt (div_pos two_pos hm')
  have hc := card_intersecting_le lo hi lo' hi' h1 h2
  have hc' : ((intersecting lo hi lo' hi').card : ℝ) ≤ ((m + n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hs : ((m + n - 1 : ℕ) : ℝ) ≤ (m : ℝ) + n := by
    have : m + n - 1 ≤ m + n := Nat.sub_le _ _
    exact_mod_cast this
  calc ∑ p ∈ intersecting lo hi lo' hi', w p
      ≤ ∑ p ∈ intersecting lo hi lo' hi', (2 / (m : ℝ)) := Finset.sum_le_sum hw
    _ = ((intersecting lo hi lo' hi').card : ℝ) * (2 / m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m + n - 1 : ℕ) : ℝ) * (2 / m) := mul_le_mul_of_nonneg_right hc' hpos
    _ ≤ ((m : ℝ) + n) * (2 / m) := mul_le_mul_of_nonneg_right hs hpos
    _ = 2 * (1 + (n : ℝ) / m) := by
        rw [show ((m : ℝ) + n) * (2 / m) = 2 * ((m : ℝ) / m) + 2 * ((n : ℝ) / m) by ring,
          div_self hm'.ne']
        ring

end SuccessiveHits

#print axioms SuccessiveHits.card_intersecting_le
#print axioms SuccessiveHits.weighted_bound
