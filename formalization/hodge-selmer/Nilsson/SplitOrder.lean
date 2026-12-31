module

public import Nilsson.SplitShear
public import Nilsson.SplitVectors
import Mathlib.Tactic.Ring

/-! Order of the orthogonal group of the split four-dimensional space. -/

@[expose] public section
noncomputable section
namespace Nilsson.Split
open Module
open scoped Classical

theorem fiber_card {X Y Z : Type*} (p : X → Y) (F : ∀ y, Nonempty ({x // p x = y} ≃ Z)) :
    Nat.card X = Nat.card Y * Nat.card Z := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv p).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun y => (F y).some))

variable {k : Type*} [Field k]

def first (U : Iso k) : {x : V k // Null x} :=
  ⟨U.val e,fun h => null_e.1 (U.val.injective (h.trans U.val.map_zero.symm)),
    (U.property e e).trans null_e.2⟩

def next (U : First k) : {x : V k // Adjacent x} := by
  refine ⟨U.val.val f,?_,(U.val.property f f).trans adjacent_f.2.1,fun t h => ?_⟩
  · have hh := U.val.property e f
    rw [U.property] at hh
    exact hh.trans adjacent_f.1
  apply adjacent_f.2.2 t
  apply U.val.val.injective
  rw [map_smul,U.property,h]

theorem first_count :
    Nat.card (Iso k) = Nat.card {x : V k // Null x} * Nat.card (First k) := by
  apply fiber_card first
  intro x
  obtain ⟨U,hu⟩ := transitive x.val x.property
  refine ⟨{
    toFun W := ⟨comp U W.val,by
      have hh : W.val.val e = x.val := congrArg Subtype.val W.property
      rw [comp_apply,hh,hu]⟩
    invFun W := ⟨comp (inv U) W.val,Subtype.ext (by
      change U.val.symm (W.val.val e) = x.val
      rw [W.property]
      exact U.val.symm_apply_eq.mpr hu.symm)⟩
    left_inv W := Subtype.ext (inv_comp U W.val)
    right_inv W := Subtype.ext (comp_inv U W.val) }⟩

theorem next_count :
    Nat.card (First k) = Nat.card {x : V k // Adjacent x} * Nat.card (Both k) := by
  apply fiber_card next
  intro x
  obtain ⟨U,he,hu⟩ := transitive_next x.val x.property
  have he' : U.val.symm e = e := by exact U.val.symm_apply_eq.mpr he.symm
  refine ⟨{
    toFun W := ⟨⟨comp U W.val.val,by rw [comp_apply,W.val.property,he]⟩,by
      have hh : W.val.val.val f = x.val := congrArg Subtype.val W.property
      change (comp U W.val.val).val f = f
      rw [comp_apply,hh,hu]⟩
    invFun W := ⟨⟨comp (inv U) W.val.val,by
      change U.val.symm (W.val.val.val e) = e
      rw [W.val.property,he']⟩,Subtype.ext (by
      change U.val.symm (W.val.val.val f) = x.val
      rw [W.property]
      exact U.val.symm_apply_eq.mpr hu.symm)⟩
    left_inv W := Subtype.ext (Subtype.ext (inv_comp U W.val.val))
    right_inv W := Subtype.ext (Subtype.ext (comp_inv U W.val.val)) }⟩

theorem orthogonal_card [Finite k] (odd : (2 : k) ≠ 0) :
    Nat.card (Iso k) = 2 * Nat.card k ^ 2 * (Nat.card k ^ 2 - 1)^2 := by
  have h : Nat.card k ^ 2 - 1 = (Nat.card k - 1) * (Nat.card k + 1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,← pow_two]
    omega
  rw [first_count,next_count,null_count odd,adjacent_count odd,both_count odd,h]
  ring

end Nilsson.Split
end
