import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SpacedCounts

This file formalizes the counting part of §10 of the manuscript.

For a fixed label `j`, the counts of reference lines in the four positions
`(j,+), (j,-), (-j,+), (-j,-)` are the natural numbers `A, B, C, D`.
Each pairing creates one line of each superscript, so `A + C = B + D`.

We cancel `min A D` (first with fourth) and `min B C` (second with third).
The residual counts are the truncated differences.

Out of scope, and not formalized: algebraicity of the pairings
(Lefschetz (1,1)), the invariant tensors of Section 6, and the identity
`b_0 = 0`. Only the exact counting statements are proved here.
-/

namespace SpacedCounts

/-- Scope: a single label `j`. From `A + C = B + D` we get `A - D = B - C`
in `ℤ`. After cancelling `min A D` and `min B C`:

* the residual at `(j,+)` equals the residual at `(j,-)`;
* the residual at `(-j,+)` equals the residual at `(-j,-)`;
* only one label orientation survives;
* the signed residual equals the signed imbalance `A - D`. -/
theorem single_collection (A B C D : ℕ) (h : A + C = B + D) :
    ((A : ℤ) - D = (B : ℤ) - C) ∧
    (A - min A D = B - min B C) ∧
    (C - min B C = D - min A D) ∧
    (A - min A D = 0 ∨ D - min A D = 0) ∧
    (((A - min A D : ℕ) : ℤ) - ((D - min A D : ℕ) : ℤ) = (A : ℤ) - D) := by
  simp only [Nat.min_def]
  split_ifs <;> omega

/-- Scope: a single label, split by the sign of the imbalance `A - D`.
The three cases are positive, zero and negative imbalance. -/
theorem single_collection_cases (A B C D : ℕ) (h : A + C = B + D) :
    ((A : ℤ) - D > 0 →
      A - min A D = A - D ∧ B - min B C = A - D ∧
      C - min B C = 0 ∧ D - min A D = 0) ∧
    ((A : ℤ) - D = 0 →
      A - min A D = 0 ∧ B - min B C = 0 ∧
      C - min B C = 0 ∧ D - min A D = 0) ∧
    ((A : ℤ) - D < 0 →
      A - min A D = 0 ∧ B - min B C = 0 ∧
      C - min B C = D - A ∧ D - min A D = D - A) := by
  simp only [Nat.min_def]
  split_ifs <;> omega

/-- Scope: an order-three orbit, i.e. three collections `i : Fin 3` with
common signed imbalance `k = A i - D i`.

Set `p = k.toNat` and `q = (-k).toNat`. For every `i`:

* the residuals at `(j,±)` both equal `p`;
* the residuals at `(-j,±)` both equal `q`.

So `p` all-positive and `p` all-negative triples with orientation `j`,
together with `q` of each with orientation `-j`, exhaust all residual
lines exactly. Moreover `p * q = 0`, so at most one orientation is used,
and `p - q = k`. The cases `k > 0`, `k = 0` and `k < 0` are all covered. -/
theorem three_collections (A B C D : Fin 3 → ℕ) (k : ℤ)
    (hbal : ∀ i, A i + C i = B i + D i)
    (himb : ∀ i, (A i : ℤ) - D i = k) :
    (∀ i, A i - min (A i) (D i) = k.toNat ∧
          B i - min (B i) (C i) = k.toNat ∧
          D i - min (A i) (D i) = (-k).toNat ∧
          C i - min (B i) (C i) = (-k).toNat) ∧
    k.toNat * (-k).toNat = 0 ∧
    ((k.toNat : ℤ) - ((-k).toNat : ℤ) = k) := by
  by_cases hk0 : 0 ≤ k
  · have e1 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    have e2 : (-k).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hb := hbal i
      have hk := himb i
      rw [e2]
      simp only [Nat.min_def]
      split_ifs <;> omega
    · rw [e2]
      simp
    · rw [e2]
      omega
  · have e1 : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have e2 : k.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hb := hbal i
      have hk := himb i
      rw [e2]
      simp only [Nat.min_def]
      split_ifs <;> omega
    · rw [e2]
      simp
    · rw [e2]
      omega

/-- Scope: an order-three orbit with zero imbalance. Every residual
vanishes, so no triples are needed. -/
theorem three_collections_zero (A B C D : Fin 3 → ℕ)
    (hbal : ∀ i, A i + C i = B i + D i)
    (himb : ∀ i, (A i : ℤ) - D i = 0) :
    ∀ i, A i - min (A i) (D i) = 0 ∧ B i - min (B i) (C i) = 0 ∧
         D i - min (A i) (D i) = 0 ∧ C i - min (B i) (C i) = 0 := by
  intro i
  have h := (three_collections A B C D 0 hbal himb).1 i
  simpa using h

#print axioms SpacedCounts.single_collection
#print axioms SpacedCounts.single_collection_cases
#print axioms SpacedCounts.three_collections
#print axioms SpacedCounts.three_collections_zero

end SpacedCounts
