import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# RanksTensor

Künneth bookkeeping for the trigraded tensor `W ⊗_F B ⊗_F C` at one embedding.

The factors have `F`-ranks `r`, `2`, `1`. At a fixed embedding their holomorphic
(type `(1,0)`) dimensions are `a`, `b`, `c`, so the antiholomorphic dimensions are
`r - a`, `2 - b`, `1 - c`. The Künneth formula then gives the Hodge numbers
`h^{3,0}, h^{2,1}, h^{1,2}, h^{0,3}` of the triple tensor product at that embedding.

The Hodge-theoretic input is only the elementary Künneth rule for tensor products of
graded vector spaces. It is encoded in the explicit formulas below. The rest is exact
integer arithmetic.
-/

namespace RanksTensor

/-- Dimension of type (3,0) in the tensor product at one embedding. -/
def h30 (_r a b c : ℤ) : ℤ := a * b * c

/-- Dimension of type (2,1). -/
def h21 (r a b c : ℤ) : ℤ :=
  a * b * (1 - c) + a * (2 - b) * c + (r - a) * b * c

/-- Dimension of type (1,2). -/
def h12 (r a b c : ℤ) : ℤ :=
  a * (2 - b) * (1 - c) + (r - a) * b * (1 - c) + (r - a) * (2 - b) * c

/-- Dimension of type (0,3). -/
def h03 (r a b c : ℤ) : ℤ := (r - a) * (2 - b) * (1 - c)

/-- The four Künneth counts sum to `2r`, which is the rank of the tensor product. -/
theorem kunneth_sum (r a b c : ℤ) :
    h30 r a b c + h21 r a b c + h12 r a b c + h03 r a b c = 2 * r := by
  simp only [h30, h21, h12, h03]
  ring

/-- Under simultaneous complements `(a,b,c) ↦ (r-a, 2-b, 1-c)`, i.e. passing to the
conjugate embedding, the four counts reverse. -/
theorem kunneth_reverse (r a b c : ℤ) :
    h30 r (r - a) (2 - b) (1 - c) = h03 r a b c ∧
    h21 r (r - a) (2 - b) (1 - c) = h12 r a b c ∧
    h12 r (r - a) (2 - b) (1 - c) = h21 r a b c ∧
    h03 r (r - a) (2 - b) (1 - c) = h30 r a b c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h30, h21, h12, h03] <;> ring

/-- Field `s = 7`: `W_r = (1,0,r)`, `B = (0,2,1)`, `C_ε = (1,ε,0)` on the embeddings of
`R = (1,9,11)`.

At these three embeddings the `(3,0)` and `(0,3)` pieces vanish, and the `(2,1)` counts
are `(2, 2rε, r)`. This is the last column, since the twist `(1)` turns `(2,1)` into
`(1,0)`. At the three conjugate embeddings (complements) the `(3,0)` and `(0,3)` pieces
also vanish. This holds for both `ε = 0, 1` and every `r ≥ 2`. -/
theorem table_s7 (r ε : ℤ) (_hr : 2 ≤ r) (_hε : ε = 0 ∨ ε = 1) :
    (h30 r 1 0 1 = 0 ∧ h03 r 1 0 1 = 0 ∧ h21 r 1 0 1 = 2) ∧
    (h30 r 0 2 ε = 0 ∧ h03 r 0 2 ε = 0 ∧ h21 r 0 2 ε = 2 * r * ε) ∧
    (h30 r r 1 0 = 0 ∧ h03 r r 1 0 = 0 ∧ h21 r r 1 0 = r) ∧
    (h30 r (r - 1) (2 - 0) (1 - 1) = 0 ∧ h03 r (r - 1) (2 - 0) (1 - 1) = 0) ∧
    (h30 r (r - 0) (2 - 2) (1 - ε) = 0 ∧ h03 r (r - 0) (2 - 2) (1 - ε) = 0) ∧
    (h30 r (r - r) (2 - 1) (1 - 0) = 0 ∧ h03 r (r - r) (2 - 1) (1 - 0) = 0) := by
  simp only [h30, h21, h03]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

/-- Field `s = 9`: `W_r = (1,r,0)`, `B = (0,1,2)`, `C_ε = (1,0,ε)` on the embeddings of
`R = (1,4,7)`.

At these three embeddings the `(3,0)` and `(0,3)` pieces vanish, and the `(2,1)` counts
are `(2, r, 2rε)`, which is the last column. At the conjugate embeddings the `(3,0)` and
`(0,3)` pieces also vanish. This holds for both `ε = 0, 1` and every `r ≥ 2`. -/
theorem table_s9 (r ε : ℤ) (_hr : 2 ≤ r) (_hε : ε = 0 ∨ ε = 1) :
    (h30 r 1 0 1 = 0 ∧ h03 r 1 0 1 = 0 ∧ h21 r 1 0 1 = 2) ∧
    (h30 r r 1 0 = 0 ∧ h03 r r 1 0 = 0 ∧ h21 r r 1 0 = r) ∧
    (h30 r 0 2 ε = 0 ∧ h03 r 0 2 ε = 0 ∧ h21 r 0 2 ε = 2 * r * ε) ∧
    (h30 r (r - 1) (2 - 0) (1 - 1) = 0 ∧ h03 r (r - 1) (2 - 0) (1 - 1) = 0) ∧
    (h30 r (r - r) (2 - 1) (1 - 0) = 0 ∧ h03 r (r - r) (2 - 1) (1 - 0) = 0) ∧
    (h30 r (r - 0) (2 - 2) (1 - ε) = 0 ∧ h03 r (r - 0) (2 - 2) (1 - ε) = 0) := by
  simp only [h30, h21, h03]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

end RanksTensor

-- Scope: the Künneth counts at one embedding sum to 2r.
#print axioms RanksTensor.kunneth_sum
-- Scope: the counts reverse under simultaneous complements (conjugate embedding).
#print axioms RanksTensor.kunneth_reverse
-- Scope: the s = 7 table, for both ε and all r ≥ 2.
#print axioms RanksTensor.table_s7
-- Scope: the s = 9 table, for both ε and all r ≥ 2.
#print axioms RanksTensor.table_s9
