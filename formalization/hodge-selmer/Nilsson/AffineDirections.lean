module

public import Nilsson.AffineEdge
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Abel

/-!
Arbitrary integral direction relations follow from the finite direction
set in eq:edge, including for targets with torsion. The proof cancels
the off-diagonal terms in pairs and never divides in the target.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I S B : Type*} [DecidableEq I] [AddCommGroup S] [Module ℚ S] [AddCommGroup B]

omit [Module ℚ S] in
theorem diff_zsmul (i : I) (a : S) (z : ℤ) (f : (I → S) → B) :
    diff i a (z • f) = z • diff i a f := by
  funext p
  simp only [diff,Pi.smul_apply,smul_sub]

theorem sum_skew (T : I → I → B) (hd : ∀ i, T i i = 0)
    (hs : ∀ i j, T i j = - T j i) (s : Finset I) : ∑ i ∈ s, ∑ j ∈ s, T i j = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi,hd,zero_add,Finset.sum_add_distrib,ih,add_zero]
    rw [add_eq_zero_iff_eq_neg,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hs i j

variable {f : Family I S B} (h : Relations f)

include h in
theorem Relations.parallel (i j k : I) (a : S) (c d : ℤ) :
    diff j (c • a) (diff k (d • a) (f i)) = 0 := by
  rw [h.scale,diff_zsmul,diff_comm j k,h.scale,diff_zsmul,h.repeat_parameter,smul_zero,
    smul_zero]

def offset (s : Finset I) (a : S) (d : I → ℤ) := ∑ j ∈ s, unit j (d j • a)

include h in
theorem Relations.uniform (i j : I) (a : S) (d : I → ℤ) (p : I → S) (s : Finset I) :
    diff j (d j • a) (f i) (p + offset s a d) = diff j (d j • a) (f i) p := by
  induction s using Finset.induction_on with
  | empty => simp [offset]
  | insert k s hk ih =>
    have he := sub_eq_zero.mp (congrFun (h.parallel i k j a (d k) (d j)) (p + offset s a d))
    have hu : offset (insert k s) a d = offset s a d + unit k (d k • a) := by
      rw [offset,Finset.sum_insert hk,add_comm]
      rfl
    rw [hu,← add_assoc]
    exact he.trans ih

include h in
theorem Relations.linear_shift (i : I) (a : S) (d : I → ℤ) (p : I → S) (s : Finset I) :
    f i (p + offset s a d) - f i p = ∑ j ∈ s, d j • diff j a (f i) p := by
  induction s using Finset.induction_on with
  | empty => simp [offset]
  | insert j s hj ih =>
    have hu : offset (insert j s) a d = offset s a d + unit j (d j • a) := by
      rw [offset,Finset.sum_insert hj,add_comm]
      rfl
    rw [hu,← add_assoc,Finset.sum_insert hj,← ih]
    have hh := h.uniform i j a d p s
    rw [show diff j (d j • a) (f i) p = d j • diff j a (f i) p from
      congrFun (h.scale i j a (d j)) p] at hh
    rw [← hh,diff]
    abel

variable [Fintype I]

def symbol (F : Family I S B) (p : I → S) (d : I → ℤ) := ∑ i, d i • F i p

omit [Module ℚ S] in
theorem offset_univ (a : S) (d : I → ℤ) :
    offset Finset.univ a d = fun i => d i • a := by
  funext j
  simp [offset,unit,Finset.sum_apply,Pi.single_apply]

include h in
theorem Relations.all_directions (p : I → S) (a : S) (d : I → ℤ) :
    symbol f (p + fun i => d i • a) d = symbol f p d := by
  rw [← offset_univ,← sub_eq_zero,symbol,symbol,← Finset.sum_sub_distrib]
  simp only [← smul_sub,h.linear_shift,Finset.smul_sum]
  apply sum_skew
  · intro i
    rw [h.self,Pi.zero_apply,smul_zero,smul_zero]
  intro i j
  rw [h.skew i j,Pi.neg_apply,smul_neg,smul_neg,smul_comm (d i) (d j)]

omit [Module ℚ S] [DecidableEq I] [AddCommGroup S] in
theorem symbol_add (F : Family I S B) (p : I → S) (d e : I → ℤ) :
    symbol F p (d+e) = symbol F p d + symbol F p e := by
  simp only [symbol,Pi.add_apply,add_smul,Finset.sum_add_distrib]

omit [Module ℚ S] [AddCommGroup S] in
theorem symbol_single (F : Family I S B) (p : I → S) (i : I) :
    symbol F p (Pi.single i 1) = F i p := by
  simp [symbol,Pi.single_apply,ite_smul]

omit [Module ℚ S] [Fintype I] in
theorem offset_single (i : I) (a : S) :
    (fun j => (Pi.single i (1 : ℤ) : I → ℤ) j • a) = unit i a := by
  funext j
  by_cases e : j = i <;> simp [e,unit]

theorem directions_iff (F : Family I S B) : Relations F ↔
    ∀ (p : I → S) (a : S) (d : I → ℤ), symbol F (p + fun i => d i • a) d = symbol F p d := by
  refine ⟨fun h => h.all_directions,?_⟩
  intro H
  constructor
  · intro i p a
    simpa only [offset_single,symbol_single] using H p a (Pi.single i 1)
  intro i j _ p a
  have he : (fun l => ((Pi.single i 1 + Pi.single j 1 : I → ℤ) l) • a) =
      unit i a + unit j a := by
    funext l
    rw [Pi.add_apply,add_smul,← offset_single,← offset_single]
    rfl
  have h := H p a (Pi.single i 1 + Pi.single j 1)
  rw [symbol_add,symbol_add,he,symbol_single,symbol_single,symbol_single,symbol_single] at h
  exact h

end Nilsson.Affine.Edge
