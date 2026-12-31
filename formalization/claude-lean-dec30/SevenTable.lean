-- Module SevenTable.
-- Formalizes the finite check that closes Section 5 of inputs/seven.tex:
-- for each of the six rows v ∈ {1,3,5,9,11,13} of the character table,
-- no triple of indices (k1,k2,k3) satisfies the three strict cyclic
-- inequalities  Û_i[k_i] > L̂_{i+1}[k_{i+1}]  (indices mod 3).
-- All list entries are multiplied by 84. The infinite tails are replaced by
-- the finite sentinels +100 (appended d_i times to U_i) and -100 (prepended
-- d_i times to L_i). These are faithful because every entry lies strictly
-- between 0 and 84 (lemma `entries_bounds`).
-- The cyclic equality L_{i+1} = U_i is built in: L2 = U1, L3 = U2, L1 = U3.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SevenTable

/-- Row index `r = 0..5` corresponds to `v = 1,3,5,9,11,13`. -/
def vOf : Nat → Nat
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 9 | 4 => 11 | _ => 13

/-- `84 U_1 = 84 L_2`. -/
def U1 : Nat → List Int
  | 0 => [9, 9, 51, 51]
  | 1 => [27, 27, 69, 69]
  | 2 => [3, 3, 45, 45]
  | 3 => [39, 39, 81, 81]
  | 4 => [15, 15, 57, 57]
  | _ => [33, 33, 75, 75]

/-- `84 U_2 = 84 L_3`. -/
def U2 : Nat → List Int
  | 0 => [16, 44, 72, 72]
  | 1 => [20, 48, 48, 76]
  | 2 => [24, 24, 52, 80]
  | 3 => [4, 32, 60, 60]
  | 4 => [8, 36, 36, 64]
  | _ => [12, 12, 40, 68]

/-- `84 U_3 = 84 L_1`. -/
def U3 : Nat → List Int
  | 0 => [2, 30, 30, 58]
  | 1 => [6, 6, 34, 62]
  | 2 => [10, 38, 66, 66]
  | 3 => [18, 18, 46, 74]
  | 4 => [22, 50, 78, 78]
  | _ => [26, 54, 54, 82]

/-- Cyclic equality of lists: `L_{i+1} = U_i`. -/
def L1 (r : Nat) : List Int := U3 r
def L2 (r : Nat) : List Int := U1 r
def L3 (r : Nat) : List Int := U2 r

/-- Holomorphic dimensions `d = (d1,d2,d3)`. -/
def d1 : Nat → Nat
  | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 2 | _ => 1
def d2 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1 | _ => 2
def d3 : Nat → Nat
  | 0 => 2 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 0 | _ => 0

/-- `Û_i`: append `d_i` copies of the sentinel `+100`. -/
def U1h (r : Nat) : List Int := U1 r ++ List.replicate (d1 r) 100
def U2h (r : Nat) : List Int := U2 r ++ List.replicate (d2 r) 100
def U3h (r : Nat) : List Int := U3 r ++ List.replicate (d3 r) 100

/-- `L̂_i`: prepend `d_i` copies of the sentinel `-100`. -/
def L1h (r : Nat) : List Int := List.replicate (d1 r) (-100) ++ L1 r
def L2h (r : Nat) : List Int := List.replicate (d2 r) (-100) ++ L2 r
def L3h (r : Nat) : List Int := List.replicate (d3 r) (-100) ++ L3 r

/-- Index ranges `0 ≤ k_i < 4 + d_i`. -/
def InRange (r k1 k2 k3 : Nat) : Prop :=
  k1 < 4 + d1 r ∧ k2 < 4 + d2 r ∧ k3 < 4 + d3 r

/-- The three strict cyclic inequalities (4) for `j = i+1`. -/
def Strict (r k1 k2 k3 : Nat) : Prop :=
  (U1h r).getD k1 0 > (L2h r).getD k2 0 ∧
  (U2h r).getD k2 0 > (L3h r).getD k3 0 ∧
  (U3h r).getD k3 0 > (L1h r).getD k1 0

instance instDecStrict (r k1 k2 k3 : Nat) : Decidable (Strict r k1 k2 k3) :=
  inferInstanceAs (Decidable (
    (U1h r).getD k1 0 > (L2h r).getD k2 0 ∧
    (U2h r).getD k2 0 > (L3h r).getD k3 0 ∧
    (U3h r).getD k3 0 > (L1h r).getD k1 0))

/-- Boolean enumeration over all index triples in range. -/
def check (r : Nat) : Bool :=
  (List.range (4 + d1 r)).all fun k1 =>
    (List.range (4 + d2 r)).all fun k2 =>
      (List.range (4 + d3 r)).all fun k3 => !decide (Strict r k1 k2 k3)

theorem cyclic_eq (r : Nat) : L2 r = U1 r ∧ L3 r = U2 r ∧ L1 r = U3 r :=
  ⟨rfl, rfl, rfl⟩

/-- Each list has four entries, strictly between 0 and 84 (that is, between 0 and 1 before scaling). -/
theorem entries_bounds (r : Nat) (hr : r < 6) :
    (U1 r).length = 4 ∧ (U2 r).length = 4 ∧ (U3 r).length = 4 ∧
    (∀ x ∈ U1 r, 0 < x ∧ x < 84) ∧ (∀ x ∈ U2 r, 0 < x ∧ x < 84) ∧
    (∀ x ∈ U3 r, 0 < x ∧ x < 84) := by
  interval_cases r <;> decide

theorem d_sum (r : Nat) (hr : r < 6) : d1 r + d2 r + d3 r = 3 := by
  interval_cases r <;> decide

theorem hat_lengths (r : Nat) (hr : r < 6) :
    (U1h r).length = 4 + d1 r ∧ (U2h r).length = 4 + d2 r ∧
    (U3h r).length = 4 + d3 r ∧ (L1h r).length = 4 + d1 r ∧
    (L2h r).length = 4 + d2 r ∧ (L3h r).length = 4 + d3 r := by
  interval_cases r <;> decide

theorem check_row (r : Nat) (hr : r < 6) : check r = true := by
  interval_cases r <;> decide

-- Scope: for every one of the six table rows (r < 6, i.e. v = 1,3,5,9,11,13)
-- and every index triple with 0 ≤ k_i < 4 + d_i, the three strict cyclic
-- inequalities Û_i[k_i] > L̂_{i+1}[k_{i+1}] cannot all hold.
theorem no_triplet (r : Nat) (hr : r < 6) (k1 k2 k3 : Nat)
    (hk : InRange r k1 k2 k3) : ¬ Strict r k1 k2 k3 := by
  intro h
  have hc := check_row r hr
  simp only [check, List.all_eq_true, List.mem_range] at hc
  have hc' := hc k1 hk.1 k2 hk.2.1 k3 hk.2.2
  have hd : decide (Strict r k1 k2 k3) = true := decide_eq_true h
  rw [hd] at hc'
  simp at hc'

end SevenTable

#print axioms SevenTable.no_triplet
