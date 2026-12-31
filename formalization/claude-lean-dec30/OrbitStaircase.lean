import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# OrbitStaircase: finite-index link tests for the even-lattice lists

Positions are the natural numbers `1..4`, as in the manuscript. A link goes
from position `i` to position `j` with period gap `a : ℕ`. When `a = 0` we
require `i < j`. Its coordinates are `target - source - (2a, 2a)`.

Notes on the literal task:

* Literally, "every candidate with `a > 0` forces `a = 1, i = 4, j = 1, c = 0`"
  is false for large `c`. For example, with `c = 3, i = 1, j = 3, a = 1` the
  coordinates are `(0, -3)`. This is proved below as `literal_claim_false`.
* The manuscript speaks of a *return* link from the last pair to the first,
  i.e. `j ≤ i`. With that hypothesis the claim holds (`return_candidate`).
  At `c = 0` it holds for all links with `a > 0` (`candidate_pos_gap_c0`).
-/

namespace OrbitStaircase

/-! ## Length four: (0,0), (-1,0), (c-1,-1), (c-2,-1) -/

def px (c : ℤ) : ℕ → ℤ
  | 1 => 0
  | 2 => -1
  | 3 => c - 1
  | _ => c - 2

def py : ℕ → ℤ
  | 1 => 0
  | 2 => 0
  | _ => -1

lemma px_one (c : ℤ) : px c 1 = 0 := rfl
lemma px_two (c : ℤ) : px c 2 = -1 := rfl
lemma px_three (c : ℤ) : px c 3 = c - 1 := rfl
lemma px_four (c : ℤ) : px c 4 = c - 2 := rfl
lemma py_one : py 1 = 0 := rfl
lemma py_two : py 2 = 0 := rfl
lemma py_three : py 3 = -1 := rfl
lemma py_four : py 4 = -1 := rfl

/-- x-coordinate of the link `i → j` with period gap `a`. -/
def linkX (c : ℤ) (i j a : ℕ) : ℤ := px c j - px c i - 2 * (a : ℤ)

/-- y-coordinate of the link `i → j` with period gap `a`. -/
def linkY (i j a : ℕ) : ℤ := py j - py i - 2 * (a : ℤ)

/-- A link: positions in `1..4`; if the period gap is `0` then `i < j`. -/
def IsLink (i j a : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ 4 ∧ 1 ≤ j ∧ j ≤ 4 ∧ (0 < a ∨ i < j)

/-- A candidate: some coordinate is nonnegative. -/
def Candidate (c : ℤ) (i j a : ℕ) : Prop :=
  0 ≤ linkX c i j a ∨ 0 ≤ linkY i j a

-- Scope: length-four list, c ≥ 0. Every link has a strictly negative coordinate.
theorem every_link_neg (c : ℤ) (hc : 0 ≤ c) (i j a : ℕ) (h : IsLink i j a) :
    linkX c i j a < 0 ∨ linkY i j a < 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  interval_cases i <;> interval_cases j <;>
    simp only [linkX, linkY, px_one, px_two, px_three, px_four,
      py_one, py_two, py_three, py_four] <;> omega

-- Scope: length four, c ≥ 0. A return candidate (j ≤ i, a > 0) has a=1, i=4, j=1, c=0.
theorem return_candidate (c : ℤ) (hc : 0 ≤ c) (i j a : ℕ) (h : IsLink i j a)
    (hcand : Candidate c i j a) (ha : 0 < a) (hji : j ≤ i) :
    a = 1 ∧ i = 4 ∧ j = 1 ∧ c = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Candidate at hcand
  interval_cases i <;> interval_cases j <;>
    simp only [linkX, linkY, px_one, px_two, px_three, px_four,
      py_one, py_two, py_three, py_four] at hcand <;> omega

-- Scope: length four, c = 0. Every candidate with a > 0 has a=1, i=4, j=1.
theorem candidate_pos_gap_c0 (i j a : ℕ) (h : IsLink i j a)
    (hcand : Candidate 0 i j a) (ha : 0 < a) :
    a = 1 ∧ i = 4 ∧ j = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Candidate at hcand
  interval_cases i <;> interval_cases j <;>
    simp only [linkX, linkY, px_one, px_two, px_three, px_four,
      py_one, py_two, py_three, py_four] at hcand <;> omega

-- Scope: length four, c = 0. Forward candidates (a = 0) are consecutive: j = i + 1.
theorem forward_candidate_c0 (i j : ℕ) (h : IsLink i j 0)
    (hcand : Candidate 0 i j 0) : j = i + 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Candidate at hcand
  interval_cases i <;> interval_cases j <;>
    simp only [linkX, linkY, px_one, px_two, px_three, px_four,
      py_one, py_two, py_three, py_four] at hcand <;> omega

/-- At `c = 0` the return link `4 → 1` (gap 1) and the three consecutive
forward links are indeed candidates. -/
theorem staircase_candidates_c0 :
    Candidate 0 4 1 1 ∧ Candidate 0 1 2 0 ∧ Candidate 0 2 3 0 ∧
      Candidate 0 3 4 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · left; simp only [linkX, px_one, px_four]; omega
  · right; simp only [linkY, py_one, py_two]; omega
  · left; simp only [linkX, px_two, px_three]; omega
  · right; simp only [linkY, py_three, py_four]; omega

-- Scope: the literal task statement (without j ≤ i) is false; counterexample c=3, 1→3, a=1.
theorem literal_claim_false :
    ¬ (∀ c : ℤ, 0 ≤ c → ∀ i j a : ℕ, IsLink i j a → Candidate c i j a →
        0 < a → a = 1 ∧ i = 4 ∧ j = 1 ∧ c = 0) := by
  intro h
  have := h 3 (by norm_num) 1 3 1 (by unfold IsLink; omega)
    (by left; simp only [linkX, px_one, px_three]; omega) (by norm_num)
  omega

/-! ## Length three: (0,0), (-1,0), (c,-1), arbitrary integer c -/

def qx (c : ℤ) : ℕ → ℤ
  | 1 => 0
  | 2 => -1
  | _ => c

def qy : ℕ → ℤ
  | 1 => 0
  | 2 => 0
  | _ => -1

lemma qx_one (c : ℤ) : qx c 1 = 0 := rfl
lemma qx_two (c : ℤ) : qx c 2 = -1 := rfl
lemma qx_three (c : ℤ) : qx c 3 = c := rfl
lemma qy_one : qy 1 = 0 := rfl
lemma qy_two : qy 2 = 0 := rfl
lemma qy_three : qy 3 = -1 := rfl

def link3X (c : ℤ) (i j a : ℕ) : ℤ := qx c j - qx c i - 2 * (a : ℤ)
def link3Y (i j a : ℕ) : ℤ := qy j - qy i - 2 * (a : ℤ)

def IsLink3 (i j a : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ 3 ∧ 1 ≤ j ∧ j ≤ 3 ∧ (0 < a ∨ i < j)

def Cand3 (c : ℤ) (i j a : ℕ) : Prop :=
  0 ≤ link3X c i j a ∨ 0 ≤ link3Y i j a

-- Scope: length three, any integer c. Every link has a strictly negative coordinate.
theorem every_link3_neg (c : ℤ) (i j a : ℕ) (h : IsLink3 i j a) :
    link3X c i j a < 0 ∨ link3Y i j a < 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  interval_cases i <;> interval_cases j <;>
    simp only [link3X, link3Y, qx_one, qx_two, qx_three,
      qy_one, qy_two, qy_three] <;> omega

-- Scope: length three. A degree-one return 3 → {1,2} (gap 1) forces c ≤ -2.
theorem return3 (c : ℤ) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (h : Cand3 c 3 j 1) : c ≤ -2 := by
  unfold Cand3 at h
  interval_cases j <;>
    simp only [link3X, link3Y, qx_one, qx_two, qx_three,
      qy_one, qy_two, qy_three] at h <;> omega

-- Scope: length three. An incoming degree-one link {1,2} → 3 (gap 0) forces c ≥ -1.
theorem incoming3 (c : ℤ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    (h : Cand3 c i 3 0) : -1 ≤ c := by
  unfold Cand3 at h
  interval_cases i <;>
    simp only [link3X, link3Y, qx_one, qx_two, qx_three,
      qy_one, qy_two, qy_three] at h <;> omega

-- Scope: length three, any integer c. Return and incoming candidates are incompatible.
theorem return_incoming_incompatible (c : ℤ) :
    ¬ ((∃ j, 1 ≤ j ∧ j ≤ 2 ∧ Cand3 c 3 j 1) ∧
       (∃ i, 1 ≤ i ∧ i ≤ 2 ∧ Cand3 c i 3 0)) := by
  rintro ⟨⟨j, hj1, hj2, hj⟩, ⟨i, hi1, hi2, hi⟩⟩
  have h1 := return3 c j hj1 hj2 hj
  have h2 := incoming3 c i hi1 hi2 hi
  omega

-- Scope: length three. No degree-one (gap 1) candidate link inside the first pair.
theorem no_cycle_first_pair (c : ℤ) (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2)
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2) : ¬ Cand3 c i j 1 := by
  intro h
  unfold Cand3 at h
  interval_cases i <;> interval_cases j <;>
    simp only [link3X, link3Y, qx_one, qx_two, qy_one, qy_two] at h <;> omega

end OrbitStaircase

#print axioms OrbitStaircase.every_link_neg
#print axioms OrbitStaircase.return_candidate
#print axioms OrbitStaircase.candidate_pos_gap_c0
#print axioms OrbitStaircase.forward_candidate_c0
#print axioms OrbitStaircase.staircase_candidates_c0
#print axioms OrbitStaircase.literal_claim_false
#print axioms OrbitStaircase.every_link3_neg
#print axioms OrbitStaircase.return3
#print axioms OrbitStaircase.incoming3
#print axioms OrbitStaircase.return_incoming_incompatible
#print axioms OrbitStaircase.no_cycle_first_pair
