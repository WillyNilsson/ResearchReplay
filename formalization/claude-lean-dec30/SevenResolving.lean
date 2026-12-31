import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SevenResolving

Combinatorial core of the resolution step (Section 2 of the manuscript):

* Arithmetic part. Components carry signed integer orders. Blowing up the
  intersection of components with orders `a > 0` and `-b < 0` inserts a
  component of order `a - b`. Two orders `x, y` form an *opposite pair* when
  `x * y < 0`. The *sum* of the pair is `|x| + |y|`.
  We show that every new opposite pair `(c, a - b)` has sum strictly
  smaller than `a + b`. This holds when `(a, -b)` is a maximal pair, and it
  covers a third component `c` of either sign as well as `c = a` and
  `c = -b`. For the two original components the new sum is at most
  `max a b`.
* Termination part. Replace one occurrence of the maximum of a finite list
  of sums by finitely many strictly smaller positive entries. The resulting
  relation is well-founded, so no infinite chain of such steps exists.

No geometry is formalized. That includes normal crossings, the deck orbit
and strict transforms.
-/

namespace SevenResolving

/-! ## Arithmetic: descent of the sum of opposite pairs -/

/-- A new opposite pair `(c, a-b)` is dominated by an old opposite pair:
either `(c, a)` or `(c, -b)`. The one used is the component whose sign
is the sign of `a - b`. -/
theorem new_pair_lt_old (a b c : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hc : c * (a - b) < 0) :
    (c * a < 0 ∧ |c| + |a - b| < |c| + |a|) ∨
    (c * (-b) < 0 ∧ |c| + |a - b| < |c| + |-b|) := by
  rcases lt_trichotomy (a - b) 0 with h | h | h
  · have hc0 : 0 < c := by
      by_contra hn
      have h1 : c ≤ 0 := not_lt.mp hn
      nlinarith
    right
    refine ⟨by nlinarith, ?_⟩
    rw [abs_of_neg h, abs_neg, abs_of_pos hb]
    linarith
  · rw [h, mul_zero] at hc
    exact absurd hc (lt_irrefl 0)
  · have hc0 : c < 0 := by
      by_contra hn
      have h1 : 0 ≤ c := not_lt.mp hn
      nlinarith
    left
    refine ⟨by nlinarith, ?_⟩
    rw [abs_of_pos h, abs_of_pos ha]
    linarith

/-- Scope: the descent of the maximum. Assume `(a, -b)` is a maximal
opposite pair, so every old opposite pair involving a third component `c`
has sum at most `a + b`. Then every new opposite pair `(c, a - b)` has sum
strictly less than `a + b`. Taking `c = a` or `c = -b` covers the original
components, where the hypotheses `hca` and `hcb` hold trivially. -/
theorem descent (a b c : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hca : c * a < 0 → |c| + |a| ≤ a + b)
    (hcb : c * (-b) < 0 → |c| + |-b| ≤ a + b)
    (hc : c * (a - b) < 0) :
    |c| + |a - b| < a + b := by
  rcases new_pair_lt_old a b c ha hb hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lt_of_lt_of_le h2 (hca h1)
  · exact lt_of_lt_of_le h2 (hcb h1)

/-- For the two original components the new sum is at most `max a b`. -/
theorem orig_le_max (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    (a * (a - b) < 0 → |a| + |a - b| ≤ max a b) ∧
    ((-b) * (a - b) < 0 → |-b| + |a - b| ≤ max a b) := by
  constructor
  · intro h
    have hab : a - b < 0 := by
      by_contra hn
      have h1 : 0 ≤ a - b := not_lt.mp hn
      nlinarith
    rw [abs_of_pos ha, abs_of_neg hab]
    exact le_max_of_le_right (by linarith)
  · intro h
    have hab : 0 < a - b := by
      by_contra hn
      have h1 : a - b ≤ 0 := not_lt.mp hn
      nlinarith
    rw [abs_neg, abs_of_pos hb, abs_of_pos hab]
    exact le_max_of_le_left (by linarith)

/-! ## Termination: replacing the maximum by smaller positive entries -/

/-- `Step L' L`: `L'` is obtained from `L`, up to permutation. One
occurrence of a maximum `m` of `L` is removed, and finitely many positive
entries strictly smaller than `m` are added. -/
def Step (L' L : List ℕ) : Prop :=
  ∃ m ∈ L, (∀ x ∈ L, x ≤ m) ∧
    ∃ N : List ℕ, (∀ x ∈ N, 0 < x ∧ x < m) ∧ L'.Perm (L.erase m ++ N)

theorem exists_bound (L : List ℕ) : ∃ m, ∀ x ∈ L, x ≤ m := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max a m, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact le_max_left _ _
    · exact le_trans (hm x h) (le_max_right _ _)

theorem step_le {L' L : List ℕ} (h : Step L' L) :
    ∃ m' ∈ L, (∀ x ∈ L', x ≤ m') ∧ L'.count m' < L.count m' := by
  obtain ⟨m', hm', hmax, N, hN, hp⟩ := h
  refine ⟨m', hm', ?_, ?_⟩
  · intro x hx
    have hx' := hp.mem_iff.mp hx
    rcases List.mem_append.mp hx' with h1 | h1
    · exact hmax x (List.mem_of_mem_erase h1)
    · exact le_of_lt (hN x h1).2
  · rw [hp.count_eq, List.count_append, List.count_erase_self]
    have h0 : N.count m' = 0 :=
      List.count_eq_zero.mpr (fun h => lt_irrefl _ (hN m' h).2)
    have hpos : 0 < L.count m' := List.count_pos_iff.mpr hm'
    omega

theorem acc_aux (m : ℕ) : ∀ k : ℕ, ∀ L : List ℕ,
    (∀ x ∈ L, x ≤ m) → L.count m ≤ k → Acc Step L := by
  refine Nat.strong_induction_on m ?_
  intro m ihm k
  induction k with
  | zero =>
    intro L hL hc
    constructor
    intro L' hstep
    obtain ⟨m', hm', hL', hlt⟩ := step_le hstep
    rcases lt_or_eq_of_le (hL m' hm') with h | h
    · exact ihm m' h _ L' hL' le_rfl
    · rw [h] at hlt
      omega
  | succ k ihk =>
    intro L hL hc
    constructor
    intro L' hstep
    obtain ⟨m', hm', hL', hlt⟩ := step_le hstep
    rcases lt_or_eq_of_le (hL m' hm') with h | h
    · exact ihm m' h _ L' hL' le_rfl
    · rw [h] at hlt hL'
      exact ihk L' hL' (by omega)

/-- Scope: termination. Replacing a maximum entry by finitely many strictly
smaller positive entries is a well-founded relation on finite lists. -/
theorem step_wf : WellFounded Step :=
  ⟨fun L => by
    obtain ⟨m, hm⟩ := exists_bound L
    exact acc_aux m _ L hm le_rfl⟩

theorem no_chain_of_acc (L : List ℕ) (hacc : Acc Step L) :
    ∀ f : ℕ → List ℕ, f 0 = L → ¬ ∀ n, Step (f (n + 1)) (f n) := by
  induction hacc with
  | intro L _ ih =>
    intro f hf hs
    have h0 : Step (f 1) L := by rw [← hf]; exact hs 0
    exact ih (f 1) h0 (fun n => f (n + 1)) rfl (fun n => hs (n + 1))

/-- Scope: no infinite sequence of such replacement steps exists. -/
theorem no_infinite_chain (f : ℕ → List ℕ) :
    ¬ ∀ n, Step (f (n + 1)) (f n) :=
  no_chain_of_acc (f 0) (step_wf.apply _) f rfl

end SevenResolving

#print axioms SevenResolving.descent
#print axioms SevenResolving.orig_le_max
#print axioms SevenResolving.step_wf
#print axioms SevenResolving.no_infinite_chain
