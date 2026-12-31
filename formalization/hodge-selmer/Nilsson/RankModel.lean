module

public import Nilsson.RankTraces
public import Nilsson.RankCriterion

/-! From total-space correspondence data to the primitive obstruction.
No primitive trace or primitive algebraic identity is supplied separately. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap

variable {K E R Z : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] [FiniteDimensional K E]
    [CommRing R] [Algebra K R] {n : ℕ}
    (S : Strings K E n) (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A)
    {i : ℕ} (hi : i ≤ n) (hr : S.rest i ∈ A) {P : Pairing K (S.root i)}

/-- Transpose of a correspondence of the prescribed degree, tested on
primitive vectors using the primitive form. -/
def Transposes (i : ℕ) (P : Pairing K (S.root i)) : Prop :=
  ∀ z ∈ A, S.Lowers z (n-i) → ∃ w ∈ A, S.Lowers w (n-i) ∧
    ∀ x y, P.B (S.acts i w x) y = P.B x (S.acts i z y)

include hr in
omit [FiniteDimensional K E] in
theorem adjoint (h : S.Transposes A i P) :
    StableAdjoint P (S.action A hL i hi) := by
  intro f hf
  rw [S.action_iff A hL i hi hr] at hf ⊢
  obtain ⟨z,hz,hl,rfl⟩ := hf
  obtain ⟨w,hw,hl',he⟩ := h z hz hl
  refine ⟨w,hw,hl',P.ext_end (fun x y => ?_)⟩
  rw [he,P.adj_apply]

/-- Ordinary Künneth data, correspondence realization on the square, and
the intersection trace formula on the total space. -/
structure Product (i : ℕ) (P : Pairing K (S.root i)) (R Z : Type*)
    [CommRing R] [Algebra K R] extends TensorTest P R where
  L : End K R
  right : End K R
  comm : Commute L right
  first : ∀ a, (L^(n-i+1)) (low a) = 0
  second : ∀ a, (right^(n-i+1)) (low a) = 0
  raise : ∀ a, (L^(n-i) * right^(n-i)) (low a) = high a
  piece : Submodule K R
  degree_low : ∀ a, low a ∈ piece
  algebraic : AddSubgroup R
  cycle : ∀ f, S.block i (n-i) 0 f ∈ A → high f ∈ algebraic
  intersection : Z → R →ₗ[K] K
  test_op : Z → End K E
  test_alg : ∀ z, test_op z ∈ A
  test_deg : ∀ z, S.Lowers (test_op z) (n-i)
  coefficient : Z → K
  formula : ∀ z f, intersection z (high f) =
    coefficient z * trace K E (test_op z * S.block i (n-i) 0 f)

def square (i : ℕ) (hi : i ≤ n) (hr : S.rest i ∈ A)
    {P : Pairing K (S.root i)} (D : S.Product A i P R Z) :
    Square (S.action A hL i hi) P R Z (n-i) where
  toTensorTest := D.toTensorTest
  L := D.L
  R := D.right
  comm := D.comm
  first := D.first
  second := D.second
  raise := D.raise
  piece := D.piece
  degree_low := D.degree_low
  algebraic := D.algebraic
  identity := D.cycle 1 (by rw [S.block_one]; exact S.upper A hL hi hr)
  actions _ hf := D.cycle _ (S.top_block A hL hi hf hr)
  intersection := D.intersection
  test_op z := S.acts i (D.test_op z)
  test_mem z := (S.action_iff A hL i hi hr _).mpr ⟨_,D.test_alg z,D.test_deg z,rfl⟩
  coefficient := D.coefficient
  trace_formula z f := by rw [D.formula,S.trace_top]

end Nilsson.CycleRank.Strings
