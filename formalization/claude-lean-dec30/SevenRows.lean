-- Scope: SevenRows checks the arithmetic of the three cover rows of inputs/seven.tex.
-- Formalized here:
--   * the exponent matrix `a`, the primitive characters `v` (J = (Z/14)^x),
--     h = (1,9,11), and the shifted characters `vh k l = v k * h l mod 14`;
--   * the residues `u * a i j mod 14` are positive for every u in J;
--   * the 84-table holomorphic triples `d`, obtained from (sum of residues)/14 - 1;
--   * the conjugation identity: dim(u) + dim(-u) = 2.
-- Not formalized: the geometric formula d_{i,u} = dim H^{1,0}-eigenspace. It is the
-- definition used here, following the paper. The 84·U columns are also not
-- formalized, since they depend on Section 3, which is not provided.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SevenRows

/-- Branch exponents a_{ij} (rows i = 0,1,2, columns j = 0..3). -/
def a : Fin 3 → Fin 4 → ℕ :=
  ![![1, 5, 11, 11], ![5, 5, 8, 10], ![2, 5, 10, 11]]

/-- The six primitive characters v ∈ J = (Z/14)^×. -/
def v : Fin 6 → ℕ := ![1, 3, 5, 9, 11, 13]

/-- The order-three subgroup h = (1, 9, 11). -/
def h : Fin 3 → ℕ := ![1, 9, 11]

/-- Shifted characters v·h_l mod 14. -/
def vh (k : Fin 6) (l : Fin 3) : ℕ := v k * h l % 14

/-- Residue u·a_{ij} mod 14 (that is, 14·{u a_{ij}/14}). -/
def res (i : Fin 3) (u : ℕ) (j : Fin 4) : ℕ := u * a i j % 14

/-- Sum of the four residues of row i. -/
def resSum (i : Fin 3) (u : ℕ) : ℕ :=
  res i u 0 + res i u 1 + res i u 2 + res i u 3

/-- Holomorphic dimension d_{i,u} = ∑_j {u a_{ij}/14} - 1. -/
def dim (i : Fin 3) (u : ℕ) : ℕ := resSum i u / 14 - 1

/-- The holomorphic triples d of the 84-table, indexed by v. -/
def d : Fin 6 → Fin 3 → ℕ :=
  ![![1, 0, 2], ![0, 1, 2], ![2, 0, 1], ![0, 2, 1], ![2, 1, 0], ![1, 2, 0]]

theorem resSum_eq_sum (i : Fin 3) (u : ℕ) : resSum i u = ∑ j, res i u j := by
  rw [Fin.sum_univ_four]
  rfl

/-- Each row has sum 28. -/
theorem row_sum : ∀ i : Fin 3, ∑ j, a i j = 28 := by
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i <;> rfl

/-- Each row contains an exponent prime to 14. -/
theorem row_coprime : ∀ i : Fin 3, ∃ j : Fin 4, Nat.Coprime (a i j) 14 := by
  decide

/-- The shifted characters stay in J. -/
theorem vh_mem : ∀ k : Fin 6, ∀ l : Fin 3, ∃ m : Fin 6, vh k l = v m := by
  decide

/-- All residues are positive for the primitive characters. -/
theorem res_pos : ∀ i : Fin 3, ∀ k : Fin 6, ∀ j : Fin 4, 0 < res i (v k) j := by
  decide

/-- All residues are positive for the shifted characters. -/
theorem res_pos_vh :
    ∀ i : Fin 3, ∀ k : Fin 6, ∀ l : Fin 3, ∀ j : Fin 4, 0 < res i (vh k l) j := by
  decide

/-- Residue sums give the table directly: ∑ residues = 14·(d+1). -/
theorem resSum_table :
    ∀ k : Fin 6, ∀ l : Fin 3, ∀ i : Fin 3, resSum i (vh k l) = 14 * (d k l + 1) := by
  decide

-- Principal theorem: the six holomorphic triples of the 84-table, for all three rows.
theorem dim_table :
    ∀ k : Fin 6, ∀ l : Fin 3, ∀ i : Fin 3, dim i (vh k l) = d k l := by
  decide

/-- (d_{i,1}, d_{i,9}, d_{i,11}) = (1,0,2) for each row. -/
theorem dim_h : ∀ i : Fin 3, (dim i 1, dim i 9, dim i 11) = (1, 0, 2) := by
  decide

-- Principal theorem: complex conjugation u ↦ -u, with dimensions adding to two.
theorem dim_conj : ∀ i : Fin 3, ∀ k : Fin 6, dim i (v k) + dim i (14 - v k) = 2 := by
  decide

-- Principal bundled statement of the row checks.
theorem seven_rows :
    (∀ i : Fin 3, ∑ j, a i j = 28) ∧
    (∀ i : Fin 3, ∀ k : Fin 6, ∀ l : Fin 3, ∀ j : Fin 4, 0 < res i (vh k l) j) ∧
    (∀ k : Fin 6, ∀ l : Fin 3, ∀ i : Fin 3, dim i (vh k l) = d k l) ∧
    (∀ i : Fin 3, ∀ k : Fin 6, dim i (v k) + dim i (14 - v k) = 2) :=
  ⟨row_sum, res_pos_vh, dim_table, dim_conj⟩

end SevenRows

#print axioms SevenRows.dim_table
#print axioms SevenRows.dim_conj
#print axioms SevenRows.seven_rows
