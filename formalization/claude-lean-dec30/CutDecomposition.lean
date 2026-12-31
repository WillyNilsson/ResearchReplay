import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact decomposition of the five-point cut test

Points are `Fin 5`: hubs `a = 0`, `b = 1` and tips `2, 3, 4`.
A table is any function `Fin 5 → Fin 5 → ℝ`. A linear functional on the ten
edge coordinates is given by its coefficients `c` via `Lf c d`.
-/

namespace CutDecomposition

abbrev Table := Fin 5 → Fin 5 → ℝ

/-- The ten edges `x < y`. -/
def edges : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

/-- A linear functional on the ten edge coordinates with coefficients `c`. -/
def Lf (c d : Table) : ℝ := (edges.map fun e => c e.1 e.2 * d e.1 e.2).sum

/-- Pentagonal slack. -/
def P (d : Table) : ℝ :=
  (d 0 2 + d 1 2) + (d 0 3 + d 1 3) + (d 0 4 + d 1 4) - d 0 1 - (d 2 3 + d 2 4 + d 3 4)

/-- Triangle slacks. -/
def E (d : Table) (i : Fin 5) : ℝ := d 0 i + d 1 i - d 0 1
def A (d : Table) (j k : Fin 5) : ℝ := d 0 j + d 0 k - d j k
def B (d : Table) (j k : Fin 5) : ℝ := d 1 j + d 1 k - d j k

/-- The cut semimetric of the side indicator `u`. -/
def cut (u : Fin 5 → Bool) : Table := fun x y => if u x = u y then 0 else 1

def single (i : Fin 5) : Fin 5 → Bool := fun x => decide (x = i)
def withHub (h i : Fin 5) : Fin 5 → Bool := fun x => decide (x = h ∨ x = i)
def hubs : Fin 5 → Bool := fun x => decide (x = 0 ∨ x = 1)

/-- Shortest-path metric of `K_{2,3}` with unit edges (hubs `0,1`). -/
def m : Table := fun x y => if x = y then 0 else if hubs x = hubs y then 2 else 1

/-- Right-hand side of the coordinate identity. -/
def rhs (d : Table) : Table := fun x y =>
  -P d * m x y
  + (E d 2 * cut (single 2) x y + E d 3 * cut (single 3) x y + E d 4 * cut (single 4) x y)
  + (A d 2 3 * cut (withHub 0 4) x y + B d 2 3 * cut (withHub 1 4) x y)
  + (A d 2 4 * cut (withHub 0 3) x y + B d 2 4 * cut (withHub 1 3) x y)
  + (A d 3 4 * cut (withHub 0 2) x y + B d 3 4 * cut (withHub 1 2) x y)

-- Scope: pointwise identity 2d = -P m + Σ E_i χ_{i} + Σ (A χ_{a,i} + B χ_{b,i})
-- on every off-diagonal entry, for any symmetric table.
theorem coord_identity (d : Table) (hs : ∀ x y, d x y = d y x) :
    ∀ x y : Fin 5, x ≠ y → 2 * d x y = rhs d x y := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hxy
    | (simp [rhs, P, E, A, B, cut, single, withHub, hubs, m] <;>
        linarith [hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 2 1, hs 3 1, hs 4 1,
          hs 3 2, hs 4 2, hs 4 3])

/-- Dual identity (doubled form) for an arbitrary linear functional. -/
theorem dual_two (c d : Table) :
    2 * Lf c d = -P d * Lf c m
      + (E d 2 * Lf c (cut (single 2)) + E d 3 * Lf c (cut (single 3))
          + E d 4 * Lf c (cut (single 4)))
      + (A d 2 3 * Lf c (cut (withHub 0 4)) + B d 2 3 * Lf c (cut (withHub 1 4)))
      + (A d 2 4 * Lf c (cut (withHub 0 3)) + B d 2 4 * Lf c (cut (withHub 1 3)))
      + (A d 3 4 * Lf c (cut (withHub 0 2)) + B d 3 4 * Lf c (cut (withHub 1 2))) := by
  simp [Lf, edges, P, E, A, B, cut, single, withHub, hubs, m] <;> ring

noncomputable def tau (c : Table) : ℝ := -Lf c m / 2
noncomputable def f (c : Table) (i : Fin 5) : ℝ := Lf c (cut (single i)) / 2
/-- `g c i`, `h c i` are indexed by the remaining tip `i`. -/
noncomputable def g (c : Table) (i : Fin 5) : ℝ := Lf c (cut (withHub 0 i)) / 2
noncomputable def h (c : Table) (i : Fin 5) : ℝ := Lf c (cut (withHub 1 i)) / 2

-- Scope: the dual identity (eq. (dual)) for every linear functional and every table.
theorem dual (c d : Table) :
    Lf c d = tau c * P d + (f c 2 * E d 2 + f c 3 * E d 3 + f c 4 * E d 4)
      + (g c 4 * A d 2 3 + h c 4 * B d 2 3)
      + (g c 3 * A d 2 4 + h c 3 * B d 2 4)
      + (g c 2 * A d 3 4 + h c 2 * B d 3 4) := by
  have H := dual_two c d
  simp only [tau, f, g, h]
  linear_combination (1/2 : ℝ) * H

/-- Every cut has nonnegative pentagonal slack. -/
theorem cut_P_nonneg (u : Fin 5 → Bool) : 0 ≤ P (cut u) := by
  unfold P cut
  cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;>
    cases h4 : u 4 <;> simp [h0, h1, h2, h3, h4] <;> norm_num

-- Scope: if L passes all cuts, then the coefficients f, g, h are nonnegative.
theorem coeffs_nonneg (c : Table) (hc : ∀ u, 0 ≤ Lf c (cut u)) (i : Fin 5) :
    0 ≤ f c i ∧ 0 ≤ g c i ∧ 0 ≤ h c i := by
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonneg (hc _) (by norm_num)
  · exact div_nonneg (hc _) (by norm_num)
  · exact div_nonneg (hc _) (by norm_num)

-- Scope: L passes cuts and L(m) ≤ 0 imply L(d) ≥ 0 whenever all slacks are nonnegative.
theorem nonneg_of_slacks (c d : Table) (hc : ∀ u, 0 ≤ Lf c (cut u))
    (hm : Lf c m ≤ 0) (hP : 0 ≤ P d) (hE : ∀ i, 0 ≤ E d i)
    (hA : ∀ j k, 0 ≤ A d j k) (hB : ∀ j k, 0 ≤ B d j k) : 0 ≤ Lf c d := by
  rw [dual]
  have ht : 0 ≤ tau c := div_nonneg (by linarith) (by norm_num)
  have f2 := (coeffs_nonneg c hc 2)
  have f3 := (coeffs_nonneg c hc 3)
  have f4 := (coeffs_nonneg c hc 4)
  have p1 := mul_nonneg ht hP
  have p2 := mul_nonneg f2.1 (hE 2)
  have p3 := mul_nonneg f3.1 (hE 3)
  have p4 := mul_nonneg f4.1 (hE 4)
  have p5 := mul_nonneg f4.2.1 (hA 2 3)
  have p6 := mul_nonneg f4.2.2 (hB 2 3)
  have p7 := mul_nonneg f3.2.1 (hA 2 4)
  have p8 := mul_nonneg f3.2.2 (hB 2 4)
  have p9 := mul_nonneg f2.2.1 (hA 3 4)
  have p10 := mul_nonneg f2.2.2 (hB 3 4)
  linarith

-- Scope: if L passes cuts and L(d) < 0 for a table with nonnegative triangle
-- slacks E, A, B, then the pentagonal term τ·P(d) is negative.
theorem tauP_neg_of_violation (c d : Table) (hc : ∀ u, 0 ≤ Lf c (cut u))
    (hE : ∀ i, 0 ≤ E d i)
    (hA : ∀ j k, 0 ≤ A d j k) (hB : ∀ j k, 0 ≤ B d j k) (hneg : Lf c d < 0) :
    tau c * P d < 0 := by
  have hd := dual c d
  have f2 := (coeffs_nonneg c hc 2)
  have f3 := (coeffs_nonneg c hc 3)
  have f4 := (coeffs_nonneg c hc 4)
  have p2 := mul_nonneg f2.1 (hE 2)
  have p3 := mul_nonneg f3.1 (hE 3)
  have p4 := mul_nonneg f4.1 (hE 4)
  have p5 := mul_nonneg f4.2.1 (hA 2 3)
  have p6 := mul_nonneg f4.2.2 (hB 2 3)
  have p7 := mul_nonneg f3.2.1 (hA 2 4)
  have p8 := mul_nonneg f3.2.2 (hB 2 4)
  have p9 := mul_nonneg f2.2.1 (hA 3 4)
  have p10 := mul_nonneg f2.2.2 (hB 3 4)
  linarith

-- Scope: if L passes cuts and fails (L(d) < 0) on a table with nonnegative
-- triangle slacks and violated (P ≤ 0) pentagonal inequality at this hub pair,
-- then L(m) < 0, i.e. τ > 0.
theorem m_neg_of_violation (c d : Table) (hc : ∀ u, 0 ≤ Lf c (cut u))
    (hP : P d ≤ 0) (hE : ∀ i, 0 ≤ E d i)
    (hA : ∀ j k, 0 ≤ A d j k) (hB : ∀ j k, 0 ≤ B d j k) (hneg : Lf c d < 0) :
    Lf c m < 0 := by
  have h1 := tauP_neg_of_violation c d hc hE hA hB hneg
  have ht : 0 < tau c := by
    by_contra hcon
    have ht' : tau c ≤ 0 := not_lt.mp hcon
    have := mul_nonneg (neg_nonneg.mpr ht') (neg_nonneg.mpr hP)
    linarith
  unfold tau at ht
  linarith

end CutDecomposition

#print axioms CutDecomposition.coord_identity
#print axioms CutDecomposition.dual
#print axioms CutDecomposition.cut_P_nonneg
#print axioms CutDecomposition.coeffs_nonneg
#print axioms CutDecomposition.nonneg_of_slacks
#print axioms CutDecomposition.tauP_neg_of_violation
#print axioms CutDecomposition.m_neg_of_violation
