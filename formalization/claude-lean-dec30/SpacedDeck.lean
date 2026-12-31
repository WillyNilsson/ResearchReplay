import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SpacedDeck

This file formalizes the combinatorial step in Section 3 of the source.
The full deck characters restricting to the chosen two characters on `K`
are exactly the permutations of `(r, r+n, r+2n)` with `0 ≤ r < n`.

Residues mod `3n` are represented by integers in `[0, 3n)`. The condition
"`b - a` and `c - a` are `n` and `2n` in some order (mod `3n`)" is
expressed with `Int.emod`.
-/

namespace SpacedDeck

/-- `(a, b, c)` is one of the six permutations of `(r, r+n, r+2n)`. -/
def IsPermTriple (n r a b c : ℤ) : Prop :=
  (a = r ∧ b = r + n ∧ c = r + 2*n) ∨ (a = r ∧ b = r + 2*n ∧ c = r + n) ∨
  (a = r + n ∧ b = r ∧ c = r + 2*n) ∨ (a = r + n ∧ b = r + 2*n ∧ c = r) ∨
  (a = r + 2*n ∧ b = r ∧ c = r + n) ∨ (a = r + 2*n ∧ b = r + n ∧ c = r)

/-- The K-character condition: `b - a` and `c - a` are `n` and `2n`
(mod `3n`) in some order. -/
def KCond (n a b c : ℤ) : Prop :=
  ((b - a) % (3*n) = n ∧ (c - a) % (3*n) = 2*n) ∨
  ((b - a) % (3*n) = 2*n ∧ (c - a) % (3*n) = n)

lemma diff_cases (n x y k : ℤ) (hn : 0 < n) (hx0 : 0 ≤ x) (hx : x < 3*n)
    (hy0 : 0 ≤ y) (hy : y < 3*n) (hk0 : 0 < k) (hk : k < 3*n)
    (h : (y - x) % (3*n) = k) : y - x = k ∨ y - x = k - 3*n := by
  have e : 3*n * ((y - x) / (3*n)) + (y - x) % (3*n) = y - x := by
    first
    | exact Int.ediv_add_emod _ _
    | exact Int.mul_ediv_add_emod _ _
  rw [h] at e
  have h3 : (0:ℤ) ≤ 3*n := by linarith
  generalize (y - x) / (3*n) = q at e
  have q1 : q < 1 := by
    by_contra hq
    push_neg at hq
    have := mul_le_mul_of_nonneg_left hq h3
    linarith
  have q2 : -2 < q := by
    by_contra hq
    push_neg at hq
    have := mul_le_mul_of_nonneg_left hq h3
    linarith
  have hq : q = 0 ∨ q = -1 := by omega
  rcases hq with hq | hq
  · rw [hq] at e; left; linarith
  · rw [hq] at e; right; linarith

lemma emod_of_cases (n k x : ℤ) (_hn : 0 < n) (hk0 : 0 ≤ k) (hk : k < 3*n)
    (hx : x = k ∨ x = k - 3*n) : x % (3*n) = k := by
  rcases hx with rfl | rfl
  · exact Int.emod_eq_of_lt hk0 hk
  · have e : k - 3*n = k + 3*n*(-1) := by ring
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hk0 hk]

/-- Scope: for arbitrary `n > 0` and residues `a b c ∈ [0, 3n)`, the
K-character condition holds iff `(a,b,c)` is a permutation of
`(r, r+n, r+2n)` for a unique `r ∈ [0, n)`. -/
theorem kchar_iff (n a b c : ℤ) (hn : 0 < n)
    (ha0 : 0 ≤ a) (ha : a < 3*n) (hb0 : 0 ≤ b) (hb : b < 3*n)
    (hc0 : 0 ≤ c) (hc : c < 3*n) :
    KCond n a b c ↔ ∃! r, 0 ≤ r ∧ r < n ∧ IsPermTriple n r a b c := by
  constructor
  · intro hC
    unfold KCond at hC
    have key : ((b - a = n ∨ b - a = n - 3*n) ∧ (c - a = 2*n ∨ c - a = 2*n - 3*n)) ∨
        ((b - a = 2*n ∨ b - a = 2*n - 3*n) ∧ (c - a = n ∨ c - a = n - 3*n)) := by
      rcases hC with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨diff_cases n a b n hn ha0 ha hb0 hb hn (by linarith) h1,
          diff_cases n a c (2*n) hn ha0 ha hc0 hc (by linarith) (by linarith) h2⟩
      · right
        exact ⟨diff_cases n a b (2*n) hn ha0 ha hb0 hb (by linarith) (by linarith) h1,
          diff_cases n a c n hn ha0 ha hc0 hc hn (by linarith) h2⟩
    have hex : ∃ r, 0 ≤ r ∧ r < n ∧ IsPermTriple n r a b c := by
      unfold IsPermTriple
      rcases lt_or_ge a n with h | h
      · exact ⟨a, by omega⟩
      · rcases lt_or_ge a (2*n) with h' | h'
        · exact ⟨a - n, by omega⟩
        · exact ⟨a - 2*n, by omega⟩
    obtain ⟨r, hr⟩ := hex
    refine ⟨r, hr, ?_⟩
    intro r' hr'
    unfold IsPermTriple at hr hr'
    omega
  · rintro ⟨r, ⟨hr0, hr, hP⟩, -⟩
    unfold KCond
    unfold IsPermTriple at hP
    rcases hP with h | h | h | h | h | h <;>
    first
    | exact Or.inl ⟨emod_of_cases n n (b - a) hn (by omega) (by omega) (by omega),
        emod_of_cases n (2*n) (c - a) hn (by omega) (by omega) (by omega)⟩
    | exact Or.inr ⟨emod_of_cases n (2*n) (b - a) hn (by omega) (by omega) (by omega),
        emod_of_cases n n (c - a) hn (by omega) (by omega) (by omega)⟩

/-- Scope: every such permutation triple has coordinates in `[0, 3n)`,
three distinct entries, and no two coordinates equal to zero. -/
theorem perm_distinct (n r a b c : ℤ) (hn : 0 < n) (hr0 : 0 ≤ r) (hr : r < n)
    (h : IsPermTriple n r a b c) :
    (0 ≤ a ∧ a < 3*n ∧ 0 ≤ b ∧ b < 3*n ∧ 0 ≤ c ∧ c < 3*n) ∧
    (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
    (¬ (a = 0 ∧ b = 0) ∧ ¬ (b = 0 ∧ c = 0) ∧ ¬ (a = 0 ∧ c = 0)) := by
  unfold IsPermTriple at h
  omega

#print axioms SpacedDeck.kchar_iff
#print axioms SpacedDeck.perm_distinct

end SpacedDeck
