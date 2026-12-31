module

public import Nilsson.MomentSignAction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Even functions on the four-point torsor

The function (c,z) ↦ (t ↦ c + e(t,z)) identifies F₂ × M with
the even-sum functions when |M| = 4 and the pairing is right
nondegenerate. Equivariance was computed in oriented_eval.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign
open Finset
open scoped Classical

variable {G M : Type*} [Group G] [AddCommGroup M] [Module F M] [Fintype M]

omit [Fintype M] in
private theorem binary_double (x : M) : x+x = 0 := by
  have H := congrArg (fun c : F => c • x) (CharTwo.add_self_eq_zero (1 : F))
  simpa [add_smul] using H

theorem sum_four (hM : Fintype.card M = 4) : (∑ t : M, t) = 0 := by
  have hn : (univ.erase (0 : M)).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,hM]
    decide
  obtain ⟨a,ha⟩ := hn
  have ha' := (mem_erase.mp ha).1
  have hb : ((univ.erase (0 : M)).erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem ha,card_erase_of_mem (mem_univ _),card_univ,hM]
    decide
  obtain ⟨b,hb⟩ := hb
  obtain ⟨hba,hb'⟩ := mem_erase.mp hb
  have hb₀ := (mem_erase.mp hb').1
  have hz : a+b ≠ 0 := fun h => hba (add_left_cancel (h.trans (binary_double a).symm))
  have h₁ : a+b ≠ a := fun h => hb₀ (add_eq_left.mp h)
  have h₂ : a+b ≠ b := fun h => ha' (add_eq_right.mp h)
  have he : (univ : Finset M) = {0,a,b,a+b} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [hM,ha'.symm,hb₀.symm,hz.symm,hba.symm,h₁.symm,h₂.symm]
  rw [he,sum_insert (by simp [ha'.symm,hb₀.symm,hz.symm]),
    sum_insert (by simp [hba.symm,h₁.symm]),sum_insert (by simp [h₂.symm]),
    sum_singleton,zero_add,← add_assoc,binary_double]

def total (M : Type*) [Fintype M] : (M → F) →+ F where
  toFun f := ∑ t, f t
  map_zero' := by simp
  map_add' := by intro f g; simp [sum_add_distrib]

omit [Module F M] in
theorem even_card (hM : Fintype.card M = 4) : Nat.card (total M).ker = 8 := by
  have hs : Function.Surjective (total M) := by
    intro c
    refine ⟨fun t => if t = 0 then c else 0,?_⟩
    simp [total]
  have H := AddSubgroup.card_ker_mul_card_of_surjective hs
  rw [Nat.card_eq_fintype_card (α := M → F), Fintype.card_fun, hM, Nat.card_eq_fintype_card
    (α := F), ZMod.card] at H
  omega

namespace Coeff
variable (R : Coeff G M)

theorem eval_even (hM : Fintype.card M = 4) (p : F × M) :
    R.eval p ∈ (total M).ker := by
  change (∑ t, (p.1 + R.e t p.2)) = 0
  rw [sum_add_distrib,sum_const,card_univ,hM]
  change 4 • p.1 + ∑ t, (R.e.flip p.2) t = 0
  rw [← map_sum,sum_four hM,map_zero,add_zero]
  rw [show (4:ℕ) = 2*2 by decide,mul_smul,two_nsmul,CharTwo.add_self_eq_zero]

theorem even_bijection (hM : Fintype.card M = 4) (he : Function.Injective R.e.flip) :
    Function.Bijective (fun p : F × M => (⟨R.eval p,R.eval_even hM p⟩ : (total M).ker)) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · intro p q hp
    have H : R.eval p = R.eval q := congrArg Subtype.val hp
    have hc : p.1 = q.1 := by simpa [eval] using congrFun H 0
    refine Prod.ext hc (he ?_)
    ext t
    have ht := congrFun H t
    rw [eval,eval,hc] at ht
    exact add_left_cancel ht
  · rw [Nat.card_prod,Nat.card_eq_fintype_card (α := F),ZMod.card,
      Nat.card_eq_fintype_card (α := M),hM,even_card hM]

end Coeff
end Nilsson.Sign
end
