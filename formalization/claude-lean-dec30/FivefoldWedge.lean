import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# FivefoldWedge

Lemma `linear` of the fivefold paper: W-perp and Plücker statements.

A bivector `x ∈ ∧²(F₂⁴)` is given by six Boolean coordinates
`x12 x13 x14 x23 x24 x34`, where `xor` is addition and `&&` is
multiplication in `F₂`. Basis index `a ∈ {1,2,3,4}` is bit `a-1` of the
integer code. So the basis `1,2,4,8` matches the manuscript.

The pairing `x(u,v)` is `∑_{a<b} x_ab (u_a v_b + u_b v_a)`. The five
character pairs `(u_i, v_i)` are the integers from table (1).
-/

namespace FivefoldWedge

/-- Bit `k` of the integer code `n`, i.e. the `(k+1)`-st coordinate. -/
def bit (n k : Nat) : Bool := (n / 2 ^ k) % 2 == 1

/-- The `(a,b)` Plücker coordinate of `u ∧ v` over `F₂`, for indices `0..3`. -/
def minor (u v a b : Nat) : Bool :=
  xor (bit u a && bit v b) (bit u b && bit v a)

/-- The pairing `x(u,v)` of a bivector `x` with the wedge `u ∧ v`. -/
def pair (x12 x13 x14 x23 x24 x34 : Bool) (u v : Nat) : Bool :=
  xor (x12 && minor u v 0 1)
    (xor (x13 && minor u v 0 2)
      (xor (x14 && minor u v 0 3)
        (xor (x23 && minor u v 1 2)
          (xor (x24 && minor u v 1 3)
            (x34 && minor u v 2 3)))))

/-- The five ordered character pairs `(u_i, v_i)` of table (1). -/
def pairs : List (Nat × Nat) := [(1, 2), (4, 8), (5, 15), (9, 7), (13, 6)]

/-- The six index pairs `a < b`, as bit positions. -/
def idx : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The Plücker quadric `x12 x34 + x13 x24 + x14 x23`. -/
def plucker (x12 x13 x14 x23 x24 x34 : Bool) : Bool :=
  xor (x12 && x34) (xor (x13 && x24) (x14 && x23))

/-- Scope: the relation `∑ b_i = 0`. Each of the six Plücker coordinates of
the wedges `b_i = u_i ∧ v_i` sums to zero over the five pairs. -/
theorem sum_b_zero :
    ∀ ab ∈ idx, (pairs.map (fun p => minor p.1 p.2 ab.1 ab.2)).foldr xor false = false := by
  decide

/-- Scope: the relation `∑ b_i = 0` in its dual form. For every bivector `x`
the pairings `x(u_i,v_i)` sum to zero. -/
theorem sum_pair_zero (x12 x13 x14 x23 x24 x34 : Bool) :
    (pairs.map (fun p => pair x12 x13 x14 x23 x24 x34 p.1 p.2)).foldr xor false = false := by
  cases x12 <;> cases x13 <;> cases x14 <;> cases x23 <;> cases x24 <;> cases x34 <;> decide

/-- Scope: the W-perp statement. `x` annihilates all five `b_i` iff
`x12 = x34 = 0` and `x14 = x23 = x13 + x24`. -/
theorem W_perp (x12 x13 x14 x23 x24 x34 : Bool) :
    (∀ p ∈ pairs, pair x12 x13 x14 x23 x24 x34 p.1 p.2 = false) ↔
      (x12 = false ∧ x34 = false ∧ x14 = x23 ∧ x23 = xor x13 x24) := by
  cases x12 <;> cases x13 <;> cases x14 <;> cases x23 <;> cases x24 <;> cases x34 <;> decide

/-- Scope: the Plücker statement. A bivector in `W^⊥` satisfying the Plücker
equation is zero, so no nonzero decomposable bivector annihilates `W`. -/
theorem perp_plucker_zero (x12 x13 x14 x23 x24 x34 : Bool)
    (hW : ∀ p ∈ pairs, pair x12 x13 x14 x23 x24 x34 p.1 p.2 = false)
    (hP : plucker x12 x13 x14 x23 x24 x34 = false) :
    x12 = false ∧ x13 = false ∧ x14 = false ∧ x23 = false ∧ x24 = false ∧ x34 = false := by
  revert hW hP
  cases x12 <;> cases x13 <;> cases x14 <;> cases x23 <;> cases x24 <;> cases x34 <;> decide

end FivefoldWedge

#print axioms FivefoldWedge.sum_b_zero
#print axioms FivefoldWedge.sum_pair_zero
#print axioms FivefoldWedge.W_perp
#print axioms FivefoldWedge.perp_plucker_zero
