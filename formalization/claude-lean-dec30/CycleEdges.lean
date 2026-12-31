import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CycleEdges

This file encodes the combinatorial data of Section 1 and Section 3–4 of `cycle.tex`:
the eight even bit words of length four, their labels `l(v)`, and the matching
relation on vertices that differ in exactly two places. Everything is finite data,
and the proofs are decided by `decide`.

Coordinates `1,2,3,4` of the manuscript are the indices `0,1,2,3 : Fin 4`.

Vertex indices `Fin 8`:
`0 = A = 0000`, `1 = Ā = 1111`, `2 = B = 1100`, `3 = B̄ = 0011`,
`4 = C = 1010`, `5 = C̄ = 0101`, `6 = D = 1001`, `7 = D̄ = 0110`.

A label bit `true` means the label `p` and `false` means `0`.

Modelling choices, which come from the manuscript and are not proved here:
* `s_v̄ = s_v`, since "the two scalars within each pair agree", with
  `s_A = s_B = s_D = 1` and `s_C = -1`.
* The minimal `S²` sign on an edge `v → w` is `s_v s_w (-1)^{#point-to-line maps}`.
  The manuscript says that the label pairings contribute trivially.
* Each degree-one exterior generator at an unchanged place is odd under
  inversion (parity), so it contributes a factor `-1`.
-/

namespace CycleEdges

/-- The eight even bit words. -/
def word : Fin 8 → Fin 4 → Bool :=
  ![![false, false, false, false], ![true, true, true, true],
    ![true, true, false, false], ![false, false, true, true],
    ![true, false, true, false], ![false, true, false, true],
    ![true, false, false, true], ![false, true, true, false]]

/-- The labels `l(v) = l(v̄)` from the table. -/
def lab : Fin 8 → Fin 4 → Bool :=
  ![![true, false, false, true], ![true, false, false, true],
    ![false, true, true, false], ![false, true, true, false],
    ![false, false, false, false], ![false, false, false, false],
    ![false, false, false, false], ![false, false, false, false]]

/-- Complementation on vertex indices. -/
def comp : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 7, 6]

def bitN (b : Bool) : ℕ := if b then 1 else 0

/-- Weight `|v|`. -/
def weight (v : Fin 8) : ℕ :=
  bitN (word v 0) + bitN (word v 1) + bitN (word v 2) + bitN (word v 3)

/-- Number of places in which two words differ. -/
def diffCount (v w : Fin 8) : ℕ :=
  bitN (word v 0 != word w 0) + bitN (word v 1 != word w 1) +
  bitN (word v 2 != word w 2) + bitN (word v 3 != word w 3)

/-- Number of switched point-to-line maps on `v → w`, that is places with
`v_j = 1` and `w_j = 0`. -/
def ptl (v w : Fin 8) : ℕ :=
  bitN (word v 0 && !word w 0) + bitN (word v 1 && !word w 1) +
  bitN (word v 2 && !word w 2) + bitN (word v 3 && !word w 3)

/-- Matching: the words differ in exactly two places, and the labels agree at the
unchanged places. -/
abbrev Matches (v w : Fin 8) : Prop :=
  diffCount v w = 2 ∧ ∀ j : Fin 4, word v j = word w j → lab v j = lab w j

/-- The unordered edge `{a, b}`. -/
abbrev Und (a b v w : Fin 8) : Prop := (v = a ∧ w = b) ∨ (v = b ∧ w = a)

/-- The four listed edges `AD`, `BC`, `CD`, `C D̄` of (1). -/
abbrev listed (v w : Fin 8) : Prop :=
  Und 0 6 v w ∨ Und 2 4 v w ∨ Und 4 6 v w ∨ Und 4 7 v w

/-! ### Exhaustiveness of the vertex data -/

theorem word_even : ∀ v : Fin 8, weight v % 2 = 0 := by decide

theorem word_injective : ∀ v w : Fin 8, (∀ j, word v j = word w j) → v = w := by decide

theorem word_exhaustive : ∀ b0 b1 b2 b3 : Bool,
    (bitN b0 + bitN b1 + bitN b2 + bitN b3) % 2 = 0 →
    ∃ v : Fin 8, ∀ j : Fin 4, word v j = ![b0, b1, b2, b3] j := by decide

theorem comp_word : ∀ (v : Fin 8) (j : Fin 4), word (comp v) j = !word v j := by decide

theorem comp_lab : ∀ (v : Fin 8) (j : Fin 4), lab (comp v) j = lab v j := by decide

/-! ### The matching classification -/

-- Scope: for words differing in two places, matching holds exactly for the four
-- listed unordered edges or their simultaneous complements.
theorem matches_iff : ∀ v w : Fin 8, diffCount v w = 2 →
    (Matches v w ↔ listed v w ∨ listed (comp v) (comp w)) := by decide

theorem matches_iff_full : ∀ v w : Fin 8,
    Matches v w ↔ listed v w ∨ listed (comp v) (comp w) := by decide

/-! ### The changed coordinate pairs -/

theorem changed_AD : ∀ j : Fin 4,
    (word 0 j ≠ word 6 j ↔ j = 0 ∨ j = 3) ∧ (word 1 j ≠ word 7 j ↔ j = 0 ∨ j = 3) := by
  decide

theorem changed_BC : ∀ j : Fin 4,
    (word 2 j ≠ word 4 j ↔ j = 1 ∨ j = 2) ∧ (word 3 j ≠ word 5 j ↔ j = 1 ∨ j = 2) := by
  decide

theorem changed_CD : ∀ j : Fin 4,
    (word 4 j ≠ word 6 j ↔ j = 2 ∨ j = 3) ∧ (word 5 j ≠ word 7 j ↔ j = 2 ∨ j = 3) := by
  decide

theorem changed_CDbar : ∀ j : Fin 4,
    (word 4 j ≠ word 7 j ↔ j = 0 ∨ j = 1) ∧ (word 5 j ≠ word 6 j ↔ j = 0 ∨ j = 1) := by
  decide

/-! ### Minimal degree and `S²` signs -/

/-- Minimal Ext degree on `v → w`. A point-to-line map has degree one, and the
shift contributes `|w|/2 - |v|/2`. -/
def minDeg (v w : Fin 8) : ℤ := (ptl v w : ℤ) + ((weight w : ℤ) - weight v) / 2

theorem minDeg_one : ∀ v w : Fin 8, Matches v w → minDeg v w = 1 := by decide

/-- The rescaling constants `s_v`, with `s_A = s_B = s_D = 1` and `s_C = -1`,
constant on complementary pairs. -/
def s : Fin 8 → ℤ := ![1, 1, 1, 1, -1, -1, 1, 1]

def parSign (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

/-- Minimal `S²` sign on the edge `v → w`. -/
def minSign (v w : Fin 8) : ℤ := s v * s w * parSign (ptl v w)

-- Scope: the minimal S² sign is +1 on every directed matching edge.
theorem minSign_pos : ∀ v w : Fin 8, Matches v w → minSign v w = 1 := by decide

/-- Sign after multiplying by `k` exterior generators at unchanged places. Each
generator is odd under inversion. -/
def degSign (v w : Fin 8) (k : ℕ) : ℤ := minSign v w * parSign k

theorem degSign_succ (v w : Fin 8) (k : ℕ) : degSign v w (k + 1) = - degSign v w k := by
  unfold degSign parSign
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [if_neg (show ¬ (k + 1) % 2 = 0 by omega), if_pos h]
    ring
  · rw [if_pos (show (k + 1) % 2 = 0 by omega), if_neg (show ¬ k % 2 = 0 by omega)]
    ring

-- Scope: on every matching edge, multiplying by one unchanged generator negates the
-- minimal sign, so the degree-two edge sign is -1.
theorem unchanged_generator_negates : ∀ v w : Fin 8, Matches v w →
    ∀ j : Fin 4, word v j = word w j → degSign v w 1 = -1 := by decide

end CycleEdges

#print axioms CycleEdges.matches_iff
#print axioms CycleEdges.matches_iff_full
#print axioms CycleEdges.word_exhaustive
#print axioms CycleEdges.changed_AD
#print axioms CycleEdges.changed_BC
#print axioms CycleEdges.changed_CD
#print axioms CycleEdges.changed_CDbar
#print axioms CycleEdges.minDeg_one
#print axioms CycleEdges.minSign_pos
#print axioms CycleEdges.degSign_succ
#print axioms CycleEdges.unchanged_generator_negates
