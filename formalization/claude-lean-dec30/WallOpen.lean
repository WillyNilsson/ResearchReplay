import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# WallOpen: the geometric core of the interval criterion

Rows are indexed by a finite nonempty type `I`.  Row `i` has an index type
`K i` (nonemptiness of `K i` is never needed, so it is not assumed) and
rational endpoints `L i k ≤ U i k` with `L i k < 1` and `0 < U i k`.

Tie hypothesis (`TieCondition`): whenever `L i k = U i k = c`, there is
`ε > 0` such that on `(c - ε, c)` or on `(c, c + ε)` every `q` is strictly
straddled by *some* position `k'` of the same row.  This is the abstract
form of the manuscript's "immediately to the left/right" count argument.
It is not a common threshold for all rows.

Results:
* `cross_iff_straddle`: a tuple with `L i (k i) < U j (k j)` for all
  `i ≠ j` exists iff some `q ∈ (0,1)` is strictly straddled in every row
  by one tuple.
* `at_most_one_tie`: a tuple satisfying the cross inequalities has at
  most one row with `L = U`.
* `open_interval_of_straddle` and `cross_iff_open_interval`: upgrade to a
  whole open interval inside `[0,1]`, all straddled by one fixed tuple.
-/

namespace WallOpen

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The tie hypothesis: a tie `L i k = U i k = c` is approached from the
left or from the right by points strictly straddled in the same row. -/
def TieCondition {K : I → Type*} (L U : ∀ i, K i → ℚ) : Prop :=
  ∀ i (k : K i), L i k = U i k → ∃ ε : ℚ, 0 < ε ∧
    ((∀ q : ℚ, U i k - ε < q → q < U i k → ∃ k' : K i, L i k' < q ∧ q < U i k') ∨
     (∀ q : ℚ, U i k < q → q < U i k + ε → ∃ k' : K i, L i k' < q ∧ q < U i k'))

omit [Fintype I] [Nonempty I] in
/-- At most one tie in a tuple satisfying the cross inequalities. -/
theorem at_most_one_tie {K : I → Type*} (L U : ∀ i, K i → ℚ) (k : ∀ i, K i)
    (hk : ∀ i j, i ≠ j → L i (k i) < U j (k j)) {i j : I} (hij : i ≠ j)
    (hi : L i (k i) = U i (k i)) : L j (k j) < U j (k j) := by
  by_contra h
  have hj : U j (k j) ≤ L j (k j) := not_lt.1 h
  have h1 := hk i j hij
  have h2 := hk j i (Ne.symm hij)
  linarith

/-- Upgrade a single straddled point to an open interval, same tuple. -/
theorem open_interval_of_straddle {K : I → Type*} (L U : ∀ i, K i → ℚ)
    (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1) (k : ∀ i, K i)
    (hq : ∀ i, L i (k i) < q ∧ q < U i (k i)) :
    ∃ a b : ℚ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ x : ℚ, a < x → x < b → ∀ i, L i (k i) < x ∧ x < U i (k i) := by
  obtain ⟨A, hAq, hLA⟩ : ∃ A : ℚ, A < q ∧ ∀ i, L i (k i) ≤ A :=
    ⟨Finset.univ.sup' Finset.univ_nonempty (fun i => L i (k i)),
      by rw [Finset.sup'_lt_iff]; intro i _; exact (hq i).1,
      fun i => Finset.le_sup' (f := fun i => L i (k i)) (Finset.mem_univ i)⟩
  obtain ⟨B, hqB, hUB⟩ : ∃ B : ℚ, q < B ∧ ∀ i, B ≤ U i (k i) :=
    ⟨Finset.univ.inf' Finset.univ_nonempty (fun i => U i (k i)),
      by rw [Finset.lt_inf'_iff]; intro i _; exact (hq i).2,
      fun i => Finset.inf'_le (f := fun i => U i (k i)) (Finset.mem_univ i)⟩
  refine ⟨max A 0, min B 1, le_max_right _ _, ?_, min_le_right _ _, ?_⟩
  · exact lt_trans (max_lt hAq hq0) (lt_min hqB hq1)
  · intro x hax hxb i
    have h1 := le_max_left A 0
    have h2 := min_le_left B 1
    exact ⟨by linarith [hLA i], by linarith [hUB i]⟩

/-- Core direction: cross inequalities give a common strictly straddled
`q ∈ (0,1)` (possibly after changing the position in the unique tie row). -/
theorem exists_straddle_of_cross {K : I → Type*} (L U : ∀ i, K i → ℚ)
    (hLU : ∀ i k, L i k ≤ U i k) (hL1 : ∀ i k, L i k < 1) (hU0 : ∀ i k, 0 < U i k)
    (htie : TieCondition L U) (k : ∀ i, K i)
    (hk : ∀ i j, i ≠ j → L i (k i) < U j (k j)) :
    ∃ q : ℚ, 0 < q ∧ q < 1 ∧ ∃ k' : ∀ i, K i, ∀ i, L i (k' i) < q ∧ q < U i (k' i) := by
  classical
  by_cases hT : ∃ i, L i (k i) = U i (k i)
  · obtain ⟨i, hi⟩ := hT
    have hoL : ∀ j, j ≠ i → L j (k j) < U i (k i) := fun j hj => hk j i hj
    have hoU : ∀ j, j ≠ i → L i (k i) < U j (k j) := fun j hj => hk i j (Ne.symm hj)
    obtain ⟨ε, hε, hside⟩ := htie i (k i) hi
    have hc0 : 0 < U i (k i) := hU0 i (k i)
    have hc1 : U i (k i) < 1 := by rw [← hi]; exact hL1 i (k i)
    rcases hside with hleft | hright
    · let g : I → ℚ := fun j => if j = i then max (U i (k i) - ε) 0 else L j (k j)
      have hg : ∀ j, g j < U i (k i) := by
        intro j
        by_cases hj : j = i
        · have e : g j = max (U i (k i) - ε) 0 := if_pos hj
          rw [e]; exact max_lt (by linarith) hc0
        · have e : g j = L j (k j) := if_neg hj
          rw [e]; exact hoL j hj
      obtain ⟨M, hMlt, hgM⟩ : ∃ M : ℚ, M < U i (k i) ∧ ∀ j, g j ≤ M :=
        ⟨Finset.univ.sup' Finset.univ_nonempty g,
          by rw [Finset.sup'_lt_iff]; intro j _; exact hg j,
          fun j => Finset.le_sup' (f := g) (Finset.mem_univ j)⟩
      obtain ⟨q, hMq, hqc⟩ : ∃ q : ℚ, M < q ∧ q < U i (k i) :=
        ⟨(M + U i (k i)) / 2, by linarith, by linarith⟩
      have hgi := hgM i
      have e1 : g i = max (U i (k i) - ε) 0 := if_pos rfl
      rw [e1] at hgi
      have hm1 := le_max_left (U i (k i) - ε) 0
      have hm2 := le_max_right (U i (k i) - ε) 0
      obtain ⟨k', hk'⟩ := hleft q (by linarith) hqc
      refine ⟨q, by linarith, by linarith, Function.update k i k', ?_⟩
      intro j
      by_cases hj : j = i
      · subst hj
        simpa using hk'
      · have e : Function.update k i k' j = k j := by simp [hj]
        rw [e]
        have e2 : g j = L j (k j) := if_neg hj
        have hgj := hgM j
        rw [e2] at hgj
        have := hoU j hj
        constructor <;> linarith
    · let g : I → ℚ := fun j => if j = i then min (U i (k i) + ε) 1 else U j (k j)
      have hg : ∀ j, U i (k i) < g j := by
        intro j
        by_cases hj : j = i
        · have e : g j = min (U i (k i) + ε) 1 := if_pos hj
          rw [e]; exact lt_min (by linarith) hc1
        · have e : g j = U j (k j) := if_neg hj
          rw [e, ← hi]; exact hoU j hj
      obtain ⟨m, hm, hgm⟩ : ∃ m : ℚ, U i (k i) < m ∧ ∀ j, m ≤ g j :=
        ⟨Finset.univ.inf' Finset.univ_nonempty g,
          by rw [Finset.lt_inf'_iff]; intro j _; exact hg j,
          fun j => Finset.inf'_le (f := g) (Finset.mem_univ j)⟩
      obtain ⟨q, hcq, hqm⟩ : ∃ q : ℚ, U i (k i) < q ∧ q < m :=
        ⟨(U i (k i) + m) / 2, by linarith, by linarith⟩
      have hgi := hgm i
      have e1 : g i = min (U i (k i) + ε) 1 := if_pos rfl
      rw [e1] at hgi
      have hm1 := min_le_left (U i (k i) + ε) 1
      have hm2 := min_le_right (U i (k i) + ε) 1
      obtain ⟨k', hk'⟩ := hright q hcq (by linarith)
      refine ⟨q, by linarith, by linarith, Function.update k i k', ?_⟩
      intro j
      by_cases hj : j = i
      · subst hj
        simpa using hk'
      · have e : Function.update k i k' j = k j := by simp [hj]
        rw [e]
        have e2 : g j = U j (k j) := if_neg hj
        have hgj := hgm j
        rw [e2] at hgj
        have := hoL j hj
        constructor <;> linarith
  · have hT' : ∀ i, L i (k i) ≠ U i (k i) := fun i h => hT ⟨i, h⟩
    have hlt : ∀ i, L i (k i) < U i (k i) := fun i => lt_of_le_of_ne (hLU i (k i)) (hT' i)
    have hall : ∀ i j, L i (k i) < U j (k j) := by
      intro i j
      by_cases h : i = j
      · subst h; exact hlt i
      · exact hk i j h
    obtain ⟨B, hB0, hUB, hAB⟩ : ∃ B : ℚ, 0 < B ∧ (∀ i, B ≤ U i (k i)) ∧
        ∀ i, L i (k i) < B :=
      ⟨Finset.univ.inf' Finset.univ_nonempty (fun i => U i (k i)),
        by rw [Finset.lt_inf'_iff]; intro i _; exact hU0 i (k i),
        fun i => Finset.inf'_le (f := fun i => U i (k i)) (Finset.mem_univ i),
        fun i => by rw [Finset.lt_inf'_iff]; intro j _; exact hall i j⟩
    obtain ⟨A, hA1, hAB', hLA⟩ : ∃ A : ℚ, A < 1 ∧ A < B ∧ ∀ i, L i (k i) ≤ A :=
      ⟨Finset.univ.sup' Finset.univ_nonempty (fun i => L i (k i)),
        by rw [Finset.sup'_lt_iff]; intro i _; exact hL1 i (k i),
        by rw [Finset.sup'_lt_iff]; intro i _; exact hAB i,
        fun i => Finset.le_sup' (f := fun i => L i (k i)) (Finset.mem_univ i)⟩
    have h2 : max A 0 < min B 1 := max_lt (lt_min hAB' hA1) (lt_min hB0 one_pos)
    have h1 := le_max_right A 0
    have h1' := le_max_left A 0
    have h3 := min_le_left B 1
    have h3' := min_le_right B 1
    refine ⟨(max A 0 + min B 1) / 2, by linarith, by linarith, k, fun i => ?_⟩
    have := hLA i
    have := hUB i
    constructor <;> linarith

/-- Main criterion: cross inequalities for some tuple iff a common
strictly straddled `q ∈ (0,1)` for some tuple. -/
theorem cross_iff_straddle {K : I → Type*} (L U : ∀ i, K i → ℚ)
    (hLU : ∀ i k, L i k ≤ U i k) (hL1 : ∀ i k, L i k < 1) (hU0 : ∀ i k, 0 < U i k)
    (htie : TieCondition L U) :
    (∃ k : ∀ i, K i, ∀ i j, i ≠ j → L i (k i) < U j (k j)) ↔
      ∃ q : ℚ, 0 < q ∧ q < 1 ∧ ∃ k : ∀ i, K i, ∀ i, L i (k i) < q ∧ q < U i (k i) := by
  constructor
  · rintro ⟨k, hk⟩
    exact exists_straddle_of_cross L U hLU hL1 hU0 htie k hk
  · rintro ⟨q, -, -, k, hk⟩
    exact ⟨k, fun i j _ => lt_trans (hk i).1 (hk j).2⟩

/-- Open-interval form: cross inequalities for some tuple iff one tuple
strictly straddles every point of a nonempty open interval in `[0,1]`. -/
theorem cross_iff_open_interval {K : I → Type*} (L U : ∀ i, K i → ℚ)
    (hLU : ∀ i k, L i k ≤ U i k) (hL1 : ∀ i k, L i k < 1) (hU0 : ∀ i k, 0 < U i k)
    (htie : TieCondition L U) :
    (∃ k : ∀ i, K i, ∀ i j, i ≠ j → L i (k i) < U j (k j)) ↔
      ∃ k : ∀ i, K i, ∃ a b : ℚ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        ∀ x : ℚ, a < x → x < b → ∀ i, L i (k i) < x ∧ x < U i (k i) := by
  constructor
  · intro h
    obtain ⟨q, hq0, hq1, k, hk⟩ := (cross_iff_straddle L U hLU hL1 hU0 htie).1 h
    exact ⟨k, open_interval_of_straddle L U q hq0 hq1 k hk⟩
  · rintro ⟨k, a, b, -, hab, -, hx⟩
    have h := hx ((a + b) / 2) (by linarith) (by linarith)
    exact ⟨k, fun i j _ => lt_trans (h i).1 (h j).2⟩

end WallOpen

-- Scope: cross inequalities ⇔ common strictly straddled q ∈ (0,1).
#print axioms WallOpen.cross_iff_straddle
-- Scope: at most one tie row in a tuple satisfying the cross inequalities.
#print axioms WallOpen.at_most_one_tie
-- Scope: upgrade of a straddled point to an open interval (fixed tuple).
#print axioms WallOpen.open_interval_of_straddle
-- Scope: cross inequalities ⇔ one tuple straddles a whole open interval.
#print axioms WallOpen.cross_iff_open_interval
