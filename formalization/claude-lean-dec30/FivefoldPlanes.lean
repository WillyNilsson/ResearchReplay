-- Module FivefoldPlanes: finite combinatorial facts behind the five projective
-- actions on four bits (manuscript, Section "The five projective actions",
-- table (1) and the sum relation of Lemma "linear").
--
-- Encoding: elements of G = F_2^4 and characters in G^∨ are naturals 0..15
-- (packaged as Fin 16), with bit k equal to the coefficient of 2^k. The
-- ordered basis is 1,2,4,8. `dot` is the F_2 dot product of bit vectors and
-- `bxor` is bitwise addition modulo two. All three main facts are checked by
-- kernel reduction (`decide`).
--
-- Out of scope, and kept separate: the geometric statements. These are the
-- G-action on (P^1_R)^5, the fixed schemes, the linearization of
-- O(1,1,1,1,1), the Plücker argument and the orbit count. None of them is
-- formalized here, and none is assumed.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace FivefoldPlanes

/-- Bit `k` of the natural number `n`. -/
def bit (n k : Nat) : Bool := n / 2 ^ k % 2 == 1

/-- F_2 dot product of the four low bits of `a` and `b`. -/
def dot (a b : Nat) : Bool :=
  xor (xor (bit a 0 && bit b 0) (bit a 1 && bit b 1))
      (xor (bit a 2 && bit b 2) (bit a 3 && bit b 3))

/-- Bitwise addition modulo two of the four low bits. -/
def bxor (a b : Nat) : Nat :=
  (if bit a 0 != bit b 0 then 1 else 0) +
  (if bit a 1 != bit b 1 then 2 else 0) +
  (if bit a 2 != bit b 2 then 4 else 0) +
  (if bit a 3 != bit b 3 then 8 else 0)

/-- First members u_i of the five pairs in table (1). -/
def u : Fin 5 → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 9
  | 4 => 13

/-- Second members v_i of the five pairs in table (1). -/
def v : Fin 5 → Nat
  | 0 => 2
  | 1 => 8
  | 2 => 15
  | 3 => 7
  | 4 => 6

/-- `c` is a nonzero element of the plane U_i = ⟨u_i, v_i⟩. The nonzero
elements of U_i are exactly u_i, v_i and u_i + v_i. -/
def inPlane (i : Fin 5) (c : Nat) : Bool :=
  c == u i || c == v i || c == bxor (u i) (v i)

/-- `g` is annihilated by both members u_i and v_i of pair i. -/
def annihilated (i : Fin 5) (g : Nat) : Bool :=
  !(dot (u i) g) && !(dot (v i) g)

/-- The square-sign bit q_i(g) = u_i(g) v_i(g), as 0 or 1. -/
def q (i : Fin 5) (g : Nat) : Nat :=
  if dot (u i) g && dot (v i) g then 1 else 0

/-- Explicit witness: the first plane containing `c`. -/
def planeIdx (c : Nat) : Fin 5 :=
  if inPlane 0 c then 0 else if inPlane 1 c then 1 else
  if inPlane 2 c then 2 else if inPlane 3 c then 3 else 4

/-- Explicit witness: the first pair annihilating `g`. -/
def annIdx (g : Nat) : Fin 5 :=
  if annihilated 0 g then 0 else if annihilated 1 g then 1 else
  if annihilated 2 g then 2 else if annihilated 3 g then 3 else 4

/-- Sanity check of the third column of table (1): u_i + v_i. -/
theorem table_sums :
    bxor (u 0) (v 0) = 3 ∧ bxor (u 1) (v 1) = 12 ∧ bxor (u 2) (v 2) = 10 ∧
    bxor (u 3) (v 3) = 14 ∧ bxor (u 4) (v 4) = 11 := by
  decide

/-- Finite check behind `plane_unique`, with an explicit witness. -/
theorem plane_key : ∀ c : Fin 16, c ≠ 0 →
    inPlane (planeIdx c.val) c.val = true ∧
    ∀ j : Fin 5, inPlane j c.val = true → j = planeIdx c.val := by
  decide

/-- Finite check behind `annihilator_unique`, with an explicit witness. -/
theorem ann_key : ∀ g : Fin 16, g ≠ 0 →
    annihilated (annIdx g.val) g.val = true ∧
    ∀ j : Fin 5, annihilated j g.val = true → j = annIdx g.val := by
  decide

-- Scope: every nonzero four-bit character lies on exactly one of the five
-- planes U_i = {u_i, v_i, u_i + v_i} of table (1).
theorem plane_unique :
    ∀ c : Fin 16, c ≠ 0 → ∃! i : Fin 5, inPlane i c.val = true := by
  intro c hc
  obtain ⟨h1, h2⟩ := plane_key c hc
  exact ⟨planeIdx c.val, h1, h2⟩

-- Scope: every nonzero vector g in F_2^4 is annihilated by both members of
-- exactly one pair (u_i, v_i). Equivalently, the kernels U_i^⊥ have disjoint
-- nonzero parts covering G minus {0}.
theorem annihilator_unique :
    ∀ g : Fin 16, g ≠ 0 → ∃! i : Fin 5, annihilated i g.val = true := by
  intro g hg
  obtain ⟨h1, h2⟩ := ann_key g hg
  exact ⟨annIdx g.val, h1, h2⟩

-- Scope: the relation ∑_i q_i(g) = 0 mod 2 from Lemma "linear", where
-- q_i(g) = u_i(g) v_i(g). It is checked for all 16 elements g in F_2^4.
theorem sum_q_zero :
    ∀ g : Fin 16, (Finset.univ.sum fun i : Fin 5 => q i g.val) % 2 = 0 := by
  decide

end FivefoldPlanes

#print axioms FivefoldPlanes.plane_unique
#print axioms FivefoldPlanes.annihilator_unique
#print axioms FivefoldPlanes.sum_q_zero
