import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Mixed-word nilpotence criterion (abstracting "Mixed products" in serre.tex).

Letters `a : A` carry an integer weight `w a`. These are the hypotheses:
* vanishing for any word that starts with a block of at least `2n+1` letters
  of strictly positive weight, or `2n+1` of strictly negative weight, or
  `u+1` of weight zero;
* sorting: for each sign class `c`, every word `l` can be replaced by a word
  `p ++ q`. Here `p` consists exactly of the `c`-letters, numbering
  `countP c l`, and `q` has none. All three sign counts are preserved, and
  vanishing of the new word implies vanishing of `l`. This models moving
  factors into any weight order, with the letters themselves allowed to change.

Conclusion: every word of length `≥ 4n+u+1` vanishes. Under append
multiplicativity, `g` on a nonempty word is nilpotent and hence not a unit.
-/

namespace SerreNilpotent

variable {A : Type*}

def posB (w : A → ℤ) : A → Bool := fun a => decide (0 < w a)
def negB (w : A → ℤ) : A → Bool := fun a => decide (w a < 0)
def zerB (w : A → ℤ) : A → Bool := fun a => decide (w a = 0)

lemma length_eq_counts (w : A → ℤ) (l : List A) :
    l.length = l.countP (posB w) + l.countP (negB w) + l.countP (zerB w) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.length_cons]
    rcases lt_trichotomy (w a) 0 with h | h | h
    · have e1 : posB w a = false := by
        simp only [posB, decide_eq_false_iff_not]; omega
      have e2 : negB w a = true := by
        simp only [negB, decide_eq_true_eq]; omega
      have e3 : zerB w a = false := by
        simp only [zerB, decide_eq_false_iff_not]; omega
      simp [e1, e2, e3] <;> omega
    · have e1 : posB w a = false := by
        simp only [posB, decide_eq_false_iff_not]; omega
      have e2 : negB w a = false := by
        simp only [negB, decide_eq_false_iff_not]; omega
      have e3 : zerB w a = true := by
        simp only [zerB, decide_eq_true_eq]; omega
      simp [e1, e2, e3] <;> omega
    · have e1 : posB w a = true := by
        simp only [posB, decide_eq_true_eq]; omega
      have e2 : negB w a = false := by
        simp only [negB, decide_eq_false_iff_not]; omega
      have e3 : zerB w a = false := by
        simp only [zerB, decide_eq_false_iff_not]; omega
      simp [e1, e2, e3] <;> omega

-- Scope: every word of length ≥ 4n+u+1 vanishes, given block vanishing and sorting.
theorem vanish_of_long {R : Type*} [Ring R] (w : A → ℤ) (n u : ℕ) (g : List A → R)
    (hpos : ∀ p q : List A, 2 * n + 1 ≤ p.length → (∀ a ∈ p, 0 < w a) → g (p ++ q) = 0)
    (hneg : ∀ p q : List A, 2 * n + 1 ≤ p.length → (∀ a ∈ p, w a < 0) → g (p ++ q) = 0)
    (hzer : ∀ p q : List A, u + 1 ≤ p.length → (∀ a ∈ p, w a = 0) → g (p ++ q) = 0)
    (hsort : ∀ c : A → Bool, (c = posB w ∨ c = negB w ∨ c = zerB w) →
      ∀ l : List A, ∃ p q : List A, (∀ a ∈ p, c a = true) ∧ (∀ a ∈ q, c a = false) ∧
        p.length = l.countP c ∧
        (p ++ q).countP (posB w) = l.countP (posB w) ∧
        (p ++ q).countP (negB w) = l.countP (negB w) ∧
        (p ++ q).countP (zerB w) = l.countP (zerB w) ∧
        (g (p ++ q) = 0 → g l = 0))
    (l : List A) (hl : 4 * n + u + 1 ≤ l.length) : g l = 0 := by
  have hlen := length_eq_counts w l
  by_cases hp : 2 * n + 1 ≤ l.countP (posB w)
  · obtain ⟨p, q, hp1, _, hplen, _, _, _, himp⟩ := hsort (posB w) (Or.inl rfl) l
    exact himp (hpos p q (by omega) (fun a ha => by simpa [posB] using hp1 a ha))
  by_cases hn : 2 * n + 1 ≤ l.countP (negB w)
  · obtain ⟨p, q, hp1, _, hplen, _, _, _, himp⟩ := hsort (negB w) (Or.inr (Or.inl rfl)) l
    exact himp (hneg p q (by omega) (fun a ha => by simpa [negB] using hp1 a ha))
  · obtain ⟨p, q, hp1, _, hplen, _, _, _, himp⟩ := hsort (zerB w) (Or.inr (Or.inr rfl)) l
    exact himp (hzer p q (by omega) (fun a ha => by simpa [zerB] using hp1 a ha))

-- Scope: with append multiplicativity, g of a nonempty word is nilpotent, hence not a unit
-- (in particular not a nonzero scalar unit) in a nontrivial ring.
theorem nilpotent_of_mul {R : Type*} [Ring R] [Nontrivial R] (w : A → ℤ) (n u : ℕ)
    (g : List A → R)
    (hpos : ∀ p q : List A, 2 * n + 1 ≤ p.length → (∀ a ∈ p, 0 < w a) → g (p ++ q) = 0)
    (hneg : ∀ p q : List A, 2 * n + 1 ≤ p.length → (∀ a ∈ p, w a < 0) → g (p ++ q) = 0)
    (hzer : ∀ p q : List A, u + 1 ≤ p.length → (∀ a ∈ p, w a = 0) → g (p ++ q) = 0)
    (hsort : ∀ c : A → Bool, (c = posB w ∨ c = negB w ∨ c = zerB w) →
      ∀ l : List A, ∃ p q : List A, (∀ a ∈ p, c a = true) ∧ (∀ a ∈ q, c a = false) ∧
        p.length = l.countP c ∧
        (p ++ q).countP (posB w) = l.countP (posB w) ∧
        (p ++ q).countP (negB w) = l.countP (negB w) ∧
        (p ++ q).countP (zerB w) = l.countP (zerB w) ∧
        (g (p ++ q) = 0 → g l = 0))
    (hmul : ∀ l₁ l₂ : List A, g (l₁ ++ l₂) = g l₁ * g l₂)
    (l : List A) (hne : l ≠ []) : IsNilpotent (g l) ∧ ¬ IsUnit (g l) := by
  have hl1 : 1 ≤ l.length := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a t => simp
  have key : ∀ k : ℕ, ∃ m : List A, k ≤ m.length ∧ g l ^ (k + 1) = g m := by
    intro k
    induction k with
    | zero => exact ⟨l, Nat.zero_le _, pow_one _⟩
    | succ k ih =>
      obtain ⟨m, hm, he⟩ := ih
      refine ⟨l ++ m, ?_, ?_⟩
      · simp only [List.length_append]; omega
      · rw [pow_succ', he, hmul]
  obtain ⟨m, hm, he⟩ := key (4 * n + u + 1)
  have h0 : g m = 0 := vanish_of_long w n u g hpos hneg hzer hsort m hm
  refine ⟨⟨_, he.trans h0⟩, ?_⟩
  intro hu
  have h := hu.pow (4 * n + u + 1 + 1)
  rw [he, h0] at h
  exact not_isUnit_zero h

end SerreNilpotent

#print axioms SerreNilpotent.vanish_of_long
#print axioms SerreNilpotent.nilpotent_of_mul
