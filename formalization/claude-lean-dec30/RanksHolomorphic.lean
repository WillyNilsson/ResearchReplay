import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# RanksHolomorphic: arithmetic verification of the cover rows

We formalize the purely arithmetic content of Section 2 of `rank321.tex`
(lines 153–192): for each of the eight cover rows, with `N = 14` (for
`s = 7`) or `N = 9` (for `s = 9`), and each primitive `v` (i.e. `v < N`,
`gcd(v, N) = 1`):

* every residue `(v * a_j) % N` is positive, i.e. `r_j = {v a_j / N} ∈ (0,1)`;
* the residue sum is an exact multiple of `N`, namely `N * (d_v + 1)`,
  where `d_v := (∑ (v a_j) % N) / N - 1` (so `d_v = ∑ r_j - 1` exactly);
* conjugate dimensions sum to `k - 2` (`k` = number of branch points);
* the `d`-table on the representatives `R = (1,9,11)` resp. `(1,4,7)`.

The branch data (exponents `a`, divisor `n` of `f`) are the actual rows of
the source table; we check `deg (div f) = 0`, matching lengths, and the
value of `g = gcd(N, a_1, …, a_k)`.

For the two halved rows (`3_0`, `3_1` with `s = 7`, `g = 2`) we check
that the computation over `N = 14` agrees residue-by-residue with the
computation for the connected degree-seven curve with exponents `a/2`
over `N = 7`.

Out of scope (not formalized): the geometric identification of `d_v` with
the dimension of the holomorphic eigendifferentials (the Chevalley–Weil
type computation in the source). Only the arithmetic is verified here.
-/

namespace RanksHolomorphic

/-- Sum of the residues `(v * a_j) % N`. -/
def resSum (N v : ℕ) (a : List ℕ) : ℕ := (a.map (fun x => v * x % N)).sum

/-- The holomorphic dimension `d_v = (∑_j (v a_j mod N)) / N - 1`. -/
def hdim (N v : ℕ) (a : List ℕ) : ℕ := resSum N v a / N - 1

/-- A cover row: modulus `N`, branch exponents `a`, divisor `n` of `f`. -/
structure CoverRow where
  N : ℕ
  a : List ℕ
  n : List ℤ

/-! Rows for `s = 7` (`N = 14`). -/
def row7_1 : CoverRow := ⟨14, [2, 5, 5, 5, 11], [-1, 1, 1, 1, -2]⟩
def row7_2 : CoverRow := ⟨14, [2, 3, 3, 6], [-1, 2, 2, -3]⟩
def row7_30 : CoverRow := ⟨14, [8, 8, 12], [-4, 3, 1]⟩
def row7_31 : CoverRow := ⟨14, [4, 12, 12], [-2, 1, 1]⟩

/-! Rows for `s = 9` (`N = 9`). -/
def row9_1 : CoverRow := ⟨9, [2, 4, 4, 4, 4], [-1, -2, 1, 1, 1]⟩
def row9_2 : CoverRow := ⟨9, [1, 1, 1, 6], [1, 1, 1, -3]⟩
def row9_30 : CoverRow := ⟨9, [3, 7, 8], [0, 1, -1]⟩
def row9_31 : CoverRow := ⟨9, [5, 5, 8], [-1, 2, -1]⟩

/-- `g = gcd(N, a_1, …, a_k)`. -/
def gcdRow (r : CoverRow) : ℕ := r.a.foldl Nat.gcd r.N

/-- Branch data sanity: one divisor coefficient per branch point,
and `deg (div f) = 0`. -/
def BranchOK (r : CoverRow) : Prop :=
  r.a.length = r.n.length ∧ r.n.sum = 0

/-- The d-table of a row on a list of representatives. -/
def dTable (r : CoverRow) (R : List ℕ) : List ℕ := R.map (fun v => hdim r.N v r.a)

/-- Verification predicate for a row, over all primitive `v`. -/
def RowOK (r : CoverRow) : Prop :=
  ∀ v, v < r.N → Nat.Coprime v r.N →
    (∀ x ∈ r.a, 0 < v * x % r.N) ∧
    resSum r.N v r.a = r.N * (hdim r.N v r.a + 1) ∧
    hdim r.N v r.a + hdim r.N (r.N - v) r.a = r.a.length - 2

theorem row7_1_ok : RowOK row7_1 := by unfold RowOK; decide
theorem row7_2_ok : RowOK row7_2 := by unfold RowOK; decide
theorem row7_30_ok : RowOK row7_30 := by unfold RowOK; decide
theorem row7_31_ok : RowOK row7_31 := by unfold RowOK; decide
theorem row9_1_ok : RowOK row9_1 := by unfold RowOK; decide
theorem row9_2_ok : RowOK row9_2 := by unfold RowOK; decide
theorem row9_30_ok : RowOK row9_30 := by unfold RowOK; decide
theorem row9_31_ok : RowOK row9_31 := by unfold RowOK; decide

theorem branch_ok :
    BranchOK row7_1 ∧ BranchOK row7_2 ∧ BranchOK row7_30 ∧ BranchOK row7_31 ∧
    BranchOK row9_1 ∧ BranchOK row9_2 ∧ BranchOK row9_30 ∧ BranchOK row9_31 := by
  unfold BranchOK; decide

/-- `g = 2` on the last two rows of the first block, `g = 1` otherwise. -/
theorem gcd_values :
    gcdRow row7_1 = 1 ∧ gcdRow row7_2 = 1 ∧ gcdRow row7_30 = 2 ∧ gcdRow row7_31 = 2 ∧
    gcdRow row9_1 = 1 ∧ gcdRow row9_2 = 1 ∧ gcdRow row9_30 = 1 ∧ gcdRow row9_31 = 1 := by
  decide

/-- The d-table on `R = (1,9,11)` (`s=7`) and `R = (1,4,7)` (`s=9`):
row 1 gives `W_3`, row 2 gives `B`, rows `3_ε` give `C_ε`. -/
theorem d_table :
    dTable row7_1 [1, 9, 11] = [1, 0, 3] ∧
    dTable row7_2 [1, 9, 11] = [0, 2, 1] ∧
    dTable row7_30 [1, 9, 11] = [1, 0, 0] ∧
    dTable row7_31 [1, 9, 11] = [1, 1, 0] ∧
    dTable row9_1 [1, 4, 7] = [1, 3, 0] ∧
    dTable row9_2 [1, 4, 7] = [0, 1, 2] ∧
    dTable row9_30 [1, 4, 7] = [1, 0, 0] ∧
    dTable row9_31 [1, 4, 7] = [1, 0, 1] := by
  decide

/-- Reduction mod 7 of the two halved rows: residues over `N = 14` are twice
the residues of the degree-seven curve with exponents `a/2`, and the
dimensions agree. -/
theorem halved_reduction :
    row7_30.a.map (· / 2) = [4, 4, 6] ∧ row7_31.a.map (· / 2) = [2, 6, 6] ∧
    gcdRow ⟨7, [4, 4, 6], [-4, 3, 1]⟩ = 1 ∧ gcdRow ⟨7, [2, 6, 6], [-2, 1, 1]⟩ = 1 ∧
    (∀ v, v < 14 → Nat.Coprime v 14 →
      (∀ x ∈ row7_30.a, v * x % 14 = 2 * ((v % 7) * (x / 2) % 7)) ∧
      hdim 14 v row7_30.a = hdim 7 (v % 7) [4, 4, 6]) ∧
    (∀ v, v < 14 → Nat.Coprime v 14 →
      (∀ x ∈ row7_31.a, v * x % 14 = 2 * ((v % 7) * (x / 2) % 7)) ∧
      hdim 14 v row7_31.a = hdim 7 (v % 7) [2, 6, 6]) := by
  decide

/- Scope: full arithmetic verification of all eight cover rows of Section 2
(positivity of residues, exact divisibility of residue sums giving
`d_v = ∑ r_j - 1`, conjugate sums `k - 2`, the d-table on the
representatives for both ε, branch-data checks, gcd values, and the
mod-7 reduction of the halved rows). The geometric identification of
`d_v` with holomorphic dimensions is not formalized. -/
theorem cover_rows_verified :
    (RowOK row7_1 ∧ RowOK row7_2 ∧ RowOK row7_30 ∧ RowOK row7_31 ∧
      RowOK row9_1 ∧ RowOK row9_2 ∧ RowOK row9_30 ∧ RowOK row9_31) ∧
    (dTable row7_1 [1, 9, 11] = [1, 0, 3] ∧
      dTable row7_2 [1, 9, 11] = [0, 2, 1] ∧
      dTable row7_30 [1, 9, 11] = [1, 0, 0] ∧
      dTable row7_31 [1, 9, 11] = [1, 1, 0] ∧
      dTable row9_1 [1, 4, 7] = [1, 3, 0] ∧
      dTable row9_2 [1, 4, 7] = [0, 1, 2] ∧
      dTable row9_30 [1, 4, 7] = [1, 0, 0] ∧
      dTable row9_31 [1, 4, 7] = [1, 0, 1]) :=
  ⟨⟨row7_1_ok, row7_2_ok, row7_30_ok, row7_31_ok,
    row9_1_ok, row9_2_ok, row9_30_ok, row9_31_ok⟩, d_table⟩

end RanksHolomorphic

#print axioms RanksHolomorphic.cover_rows_verified
#print axioms RanksHolomorphic.halved_reduction
#print axioms RanksHolomorphic.branch_ok
#print axioms RanksHolomorphic.gcd_values
