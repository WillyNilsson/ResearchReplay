module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
The degree-one presentation in th:lift. We work in a general abelian
target group with possible torsion. Only the source of the increments
is a rational vector space. The relations imposed are exactly the axial
and two-coordinate relations of eq:edge.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I S B : Type*} [DecidableEq I] [AddCommGroup S] [AddCommGroup B]

abbrev Family (I S B : Type*) := I → (I → S) → B
def unit (i : I) (a : S) : I → S := Pi.single i a

def diff (i : I) (a : S) (f : (I → S) → B) (p : I → S) :=
  f (p + unit i a) - f p

structure Relations (f : Family I S B) : Prop where
  axial : ∀ i p a, f i (p + unit i a) = f i p
  pair : ∀ i j, i ≠ j → ∀ p a,
    f i (p + (unit i a + unit j a)) + f j (p + (unit i a + unit j a)) = f i p + f j p

theorem unit_add (i : I) (a b : S) : unit i (a+b) = unit i a + unit i b := by
  funext j
  by_cases h : j = i <;> simp [h,unit]

theorem diff_comm (i j : I) (a b : S) (f : (I → S) → B) :
    diff i a (diff j b f) = diff j b (diff i a f) := by
  funext p
  simp only [diff]
  rw [add_right_comm p (unit i a)]
  abel

theorem diff_add (i : I) (a : S) (f g : (I → S) → B) :
    diff i a (f+g) = diff i a f + diff i a g := by
  funext p
  simp only [diff,Pi.add_apply]
  abel

theorem diff_neg (i : I) (a : S) (f : (I → S) → B) :
    diff i a (-f) = -diff i a f := by
  funext p
  simp only [diff,Pi.neg_apply]
  abel

@[simp] theorem diff_zero (i : I) (a : S) :
    diff i a (0 : (I → S) → B) = 0 := by
  funext p
  simp [diff]

variable {f : Family I S B} (h : Relations f)

include h

theorem Relations.self (i : I) (a : S) : diff i a (f i) = 0 := by
  funext p
  simp [diff,h.axial]

theorem Relations.skew (i j : I) (a : S) : diff j a (f i) = -diff i a (f j) := by
  by_cases he : i = j
  · subst j; rw [h.self,neg_zero]
  funext p
  have hh := h.pair i j he p a
  rw [← add_assoc,add_right_comm p (unit i a),h.axial,add_right_comm p (unit j a),
    h.axial j] at hh
  simp only [diff,Pi.neg_apply,neg_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (hh.trans (add_comm _ _))

theorem Relations.repeat_row (i j : I) (a b : S) :
    diff j a (diff j b (f i)) = 0 := by
  rw [h.skew i j b,diff_neg,diff_comm,h.self,diff_zero,neg_zero]

theorem Relations.increment (i j : I) (a b : S) :
    diff j (a+b) (f i) = diff j a (f i) + diff j b (f i) := by
  funext p
  have e := congrFun (h.repeat_row i j a b) p
  change diff j b (f i) (p + unit j a) - diff j b (f i) p = 0 at e
  have he := sub_eq_zero.mp e
  simp only [Pi.add_apply,← he]
  simp only [diff,unit_add]
  rw [← add_assoc]
  abel

def Relations.incrementHom (i j : I) : S →+ ((I → S) → B) where
  toFun := fun a => diff j a (f i)
  map_zero' := by funext p; simp [diff,unit]
  map_add' := h.increment i j

theorem Relations.scale (i j : I) (a : S) (z : ℤ) :
    diff j (z • a) (f i) = z • diff j a (f i) :=
  map_zsmul (h.incrementHom i j) z a

theorem Relations.swap_parameters (i j k : I) (a b : S) :
    diff j a (diff k b (f i)) = -diff j b (diff k a (f i)) := by
  rw [h.skew i k b,diff_neg,diff_comm j i,h.skew k j a,diff_neg,neg_neg,
    diff_comm i k,h.skew j i b,diff_neg,diff_comm k j]

variable [Module ℚ S]

/-- Halving in the source kills the repeated-increment terms even
when B has elements of order two. -/
theorem Relations.repeat_parameter (i j k : I) (a : S) :
    diff j a (diff k a (f i)) = 0 := by
  let b := (2 : ℚ)⁻¹ • a
  have e : b+b = a := by
    unfold b
    rw [← two_smul ℚ,smul_inv_smul₀ (by norm_num : (2 : ℚ) ≠ 0)]
  have he := h.swap_parameters i j k b b
  have hz : diff j b (diff k b (f i)) + diff j b (diff k b (f i)) = 0 :=
    add_eq_zero_iff_eq_neg.mpr he
  rw [← e,h.increment i k,diff_add,diff_comm j k,h.increment i j,diff_add,
    diff_comm k j,hz,zero_add]

end Nilsson.Affine.Edge
