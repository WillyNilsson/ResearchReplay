import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MQCrossings

Ordered intersection count for two ordered families of successive sets
in a linear order (the counting fact behind `\eqref{fit}` and `\eqref{cross}`
in the manuscript).

A family `I : Fin m → Set α` is *successive* if every element of an
earlier set lies strictly below every element of a later set.
We prove that the number of pairs `(i, j)` with `I i ∩ J j` nonempty is
at most `m + l - 1`, via the injective map `(i, j) ↦ i.val + j.val`
on nonempty pairs.  (The hypothesis `m, l > 0` from the manuscript is not
needed: for `m = 0` or `l = 0` both sides are handled by the same proof.)
-/

namespace MQCrossings

open Classical

variable {α : Type*} [LinearOrder α] {m l : ℕ}

/-- A family of sets indexed by `Fin m` is successive: earlier sets lie
strictly below later sets. -/
def Successive {k : ℕ} (I : Fin k → Set α) : Prop :=
  ∀ i i' : Fin k, i < i' → ∀ x ∈ I i, ∀ y ∈ I i', x < y

/-- The set of index pairs with nonempty intersection. -/
noncomputable def crossPairs (I : Fin m → Set α) (J : Fin l → Set α) :
    Finset (Fin m × Fin l) :=
  Finset.univ.filter (fun p : Fin m × Fin l => (I p.1 ∩ J p.2).Nonempty)

/-- The row count `r_i`: number of `j` with `I i ∩ J j` nonempty. -/
noncomputable def rowCount (I : Fin m → Set α) (J : Fin l → Set α) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun j : Fin l => (I i ∩ J j).Nonempty)).card

-- Scope: main counting statement, number of nonempty intersections ≤ m + l - 1.
theorem crossing_count (I : Fin m → Set α) (J : Fin l → Set α)
    (hI : Successive I) (hJ : Successive J) :
    (crossPairs I J).card ≤ m + l - 1 := by
  calc (crossPairs I J).card
      ≤ (Finset.range (m + l - 1)).card :=
        Finset.card_le_card_of_injOn (fun p : Fin m × Fin l => p.1.val + p.2.val)
          (by
            intro a _
            have h1 := a.1.isLt
            have h2 := a.2.isLt
            have : a.1.val + a.2.val ∈ Finset.range (m + l - 1) :=
              Finset.mem_range.mpr (by omega)
            exact this)
          (by
            intro p hp q hq hpq
            have hp' := (Finset.mem_filter.mp
              (show p ∈ Finset.univ.filter
                (fun p : Fin m × Fin l => (I p.1 ∩ J p.2).Nonempty) from hp)).2
            have hq' := (Finset.mem_filter.mp
              (show q ∈ Finset.univ.filter
                (fun p : Fin m × Fin l => (I p.1 ∩ J p.2).Nonempty) from hq)).2
            have h' : (p.1 : ℕ) + p.2 = q.1 + q.2 := hpq
            obtain ⟨x, hxI, hxJ⟩ := hp'
            obtain ⟨y, hyI, hyJ⟩ := hq'
            rcases lt_trichotomy p.1 q.1 with h | h | h
            · exfalso
              have hv := Fin.lt_def.mp h
              have hxy : x < y := hI p.1 q.1 h x hxI y hyI
              have h2 : q.2 < p.2 := Fin.lt_def.mpr (by omega)
              have hyx : y < x := hJ q.2 p.2 h2 y hyJ x hxJ
              exact lt_asymm hxy hyx
            · have hv : (p.1 : ℕ) = q.1 := by rw [h]
              exact Prod.ext h (Fin.ext (by omega))
            · exfalso
              have hv := Fin.lt_def.mp h
              have hyx : y < x := hI q.1 p.1 h y hyI x hxI
              have h2 : p.2 < q.2 := Fin.lt_def.mpr (by omega)
              have hxy : x < y := hJ p.2 q.2 h2 x hxJ y hyJ
              exact lt_asymm hxy hyx)
    _ = m + l - 1 := Finset.card_range _

/-- The row counts add up to the number of nonempty pairs. -/
theorem sum_rowCount (I : Fin m → Set α) (J : Fin l → Set α) :
    ∑ i, rowCount I J i = (crossPairs I J).card := by
  unfold rowCount crossPairs
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

-- Scope: sum of the row counts is at most m + l - 1.
theorem sum_rowCount_le (I : Fin m → Set α) (J : Fin l → Set α)
    (hI : Successive I) (hJ : Successive J) :
    ∑ i, rowCount I J i ≤ m + l - 1 := by
  rw [sum_rowCount]
  exact crossing_count I J hI hJ

/-- Each row count is at most `l` (first half of `\eqref{fit}`). -/
theorem rowCount_le (I : Fin m → Set α) (J : Fin l → Set α) (i : Fin m) :
    rowCount I J i ≤ l := by
  unfold rowCount
  calc (Finset.univ.filter (fun j : Fin l => (I i ∩ J j).Nonempty)).card
      ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_filter_le _ _
    _ = l := by simp

-- Scope: arity budget of the pruning argument: with at most B retained
-- packets (m ≤ B) and l children, the sum of the r_{T,I} is ≤ l + B.
theorem arity_budget (I : Fin m → Set α) (J : Fin l → Set α)
    (hI : Successive I) (hJ : Successive J) (B : ℕ) (hB : m ≤ B) :
    ∑ i, rowCount I J i ≤ l + B := by
  have h := sum_rowCount_le I J hI hJ
  omega

end MQCrossings

#print axioms MQCrossings.crossing_count
#print axioms MQCrossings.sum_rowCount_le
#print axioms MQCrossings.arity_budget
