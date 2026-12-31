import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SerreFiltration

Combinatorial components of the proof of the filtration lemma (serre.tex, lines 271–286).

Scope: the homological input is not formalized. That input consists of Künneth,
exceptionality, splitting of two-step subquotients and the octahedral axiom.
We formalize only the purely combinatorial and arithmetic steps:

1. Width order: in a list sorted by weakly increasing width `k - j`, an earlier
   interval that contains a later one has the same endpoints.
2. An inversion count on lists. Swapping a consecutive strict degree inversion
   lowers it by exactly one. Deleting such an inverted pair lowers it by at least one.
3. Exponent vanishing: if `c₁ > c₂` and `1 + c₂ - c₁ ≥ 0`, then `1 + c₂ - c₁ = 0`.
-/

namespace SerreFiltration

/-- A factor: integer endpoints `j, k` and shift degree `c`. -/
structure Obj where
  j : ℤ
  k : ℤ
  c : ℤ

/-- Scope: width-order step. If the list is sorted by weakly increasing width
`k - j`, then for every earlier `A` and later `C` with `[j_C,k_C] ⊆ [j_A,k_A]`,
the endpoints coincide. -/
theorem nested_endpoints_eq (l : List Obj)
    (h : l.Pairwise (fun a b => a.k - a.j ≤ b.k - b.j)) :
    l.Pairwise (fun A C => A.j ≤ C.j → C.k ≤ A.k → A.j = C.j ∧ A.k = C.k) :=
  h.imp (fun hab h1 h2 => ⟨by omega, by omega⟩)

/-- Number of entries of a list with degree strictly below `q`. -/
def cntBelow (q : ℤ) : List Obj → ℕ
  | [] => 0
  | b :: l => (if b.c < q then 1 else 0) + cntBelow q l

/-- Inversion count: pairs (earlier `A`, later `C`) with `C.c < A.c`. -/
def inv : List Obj → ℕ
  | [] => 0
  | a :: l => cntBelow a.c l + inv l

lemma cntBelow_append (q : ℤ) (l1 l2 : List Obj) :
    cntBelow q (l1 ++ l2) = cntBelow q l1 + cntBelow q l2 := by
  induction l1 with
  | nil => simp [cntBelow]
  | cons b l ih =>
    rw [List.cons_append, cntBelow, cntBelow, ih]
    omega

/-- Scope: swapping a consecutive strict degree inversion `A, C` (`A.c > C.c`)
inside arbitrary prefix `p` and suffix `s` reduces the inversion count by one. -/
theorem inv_swap (p s : List Obj) (A C : Obj) (h : C.c < A.c) :
    inv (p ++ A :: C :: s) = inv (p ++ C :: A :: s) + 1 := by
  induction p with
  | nil =>
    simp only [List.nil_append, inv, cntBelow]
    have h1 : (if C.c < A.c then (1:ℕ) else 0) = 1 := if_pos h
    have h2 : (if A.c < C.c then (1:ℕ) else 0) = 0 := if_neg (by omega)
    omega
  | cons a p ih =>
    simp only [List.cons_append, inv, cntBelow_append, cntBelow]
    omega

/-- Scope: deleting a consecutive strict degree inversion `A, C` (`A.c > C.c`)
inside arbitrary prefix `p` and suffix `s` reduces the inversion count by at least one. -/
theorem inv_delete (p s : List Obj) (A C : Obj) (h : C.c < A.c) :
    inv (p ++ s) + 1 ≤ inv (p ++ A :: C :: s) := by
  induction p with
  | nil =>
    simp only [List.nil_append, inv, cntBelow]
    have h1 : (if C.c < A.c then (1:ℕ) else 0) = 1 := if_pos h
    omega
  | cons a p ih =>
    simp only [List.cons_append, inv, cntBelow_append, cntBelow]
    omega

/-- Scope: exponent vanishing. If `c₁ > c₂` and the Ext exponent `1 + c₂ - c₁`
is nonnegative, then it is zero. -/
theorem exponent_vanishes (c₁ c₂ : ℤ) (h : c₂ < c₁) (h0 : 0 ≤ 1 + c₂ - c₁) :
    1 + c₂ - c₁ = 0 := by
  omega

end SerreFiltration

#print axioms SerreFiltration.nested_endpoints_eq
#print axioms SerreFiltration.inv_swap
#print axioms SerreFiltration.inv_delete
#print axioms SerreFiltration.exponent_vanishes
