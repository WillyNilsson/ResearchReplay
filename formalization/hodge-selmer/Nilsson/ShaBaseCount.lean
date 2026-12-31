module

public import Nilsson.ShaBaseParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! Exact mean radical cardinality under detection of independent pairs. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {V Ω : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype Ω]

def sign (x : F) : ℤ := if x = 0 then 1 else -1

def Balanced (B : Ω → Pairing V) : Prop :=
  ∀ x y, LinearIndependent F ![x,y] → ∑ a, sign (B a x y) = 0

theorem orthogonal (l : Dual F V) :
    ∑ y, sign (l y) = if l = 0 then (Fintype.card V : ℤ) else 0 := by
  by_cases h : l = 0
  · simp [h,sign]
  obtain ⟨x,hx⟩ := surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self F) h 1
  have he := Equiv.sum_comp (Equiv.addRight x) (fun y => sign (l y))
  have hs : ∀ a : F, sign (a+1) = -sign a := by
    intro a
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) a with rfl|rfl <;>
      simp [sign,show (1:F)+1 = 0 by decide]
  simp only [Equiv.coe_addRight,map_add,hx,hs,sum_neg_distrib] at he
  rw [ite_eq_right h]
  omega

variable (B : Ω → Pairing V)

theorem zero_count (alt : ∀ a, Alt (B a)) (h : Balanced B) (x : V) :
    (Nat.card {a // B a x = 0} : ℤ) * Fintype.card V =
      if x = 0 then (Fintype.card Ω : ℤ) * Fintype.card V else 2 * Fintype.card Ω := by
  by_cases hx : x = 0
  · simp [hx,Nat.card_eq_fintype_card]
  rw [ite_eq_right hx]
  have he (y : V) :
      ∑ a, sign (B a x y) =
      (if y = 0 then (Fintype.card Ω : ℤ) else 0) +
      (if y = x then (Fintype.card Ω : ℤ) else 0) := by
    by_cases hz : y = 0
    · simp [hz,sign,Ne.symm hx]
    by_cases hy : y = x
    · simp [hy,sign,hx,show ∀ a, B a x x = 0 from fun a => alt a x]
    rw [ite_eq_right hz,ite_eq_right hy,add_zero]
    apply h
    rw [LinearIndependent.pair_iff' hx]
    intro c
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) c with rfl|rfl <;> simp [Ne.symm hz,Ne.symm hy]
  calc
    _ = ∑ a, ∑ y, sign (B a x y) := by
      simp_rw [orthogonal]
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]
    _ = _ := by
      rw [sum_comm]
      simp_rw [he,sum_add_distrib]
      simp [two_mul]

theorem radical_sum (alt : ∀ a, Alt (B a)) (h : Balanced B) :
    (∑ a, Nat.card (ker (B a))) * Fintype.card V + 2 * Fintype.card Ω =
      3 * Fintype.card Ω * Fintype.card V := by
  have he : (∑ a, Nat.card (ker (B a))) = ∑ x : V, Nat.card {a // B a x = 0} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,mem_ker,card_filter]
    rw [sum_comm]
  rw [he]
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => zero_count B alt h x)
  rw [← sum_mul] at hh
  have hx : (∑ x : V, if x = 0 then (Fintype.card Ω : ℤ) * Fintype.card V else 2 * Fintype.card Ω) =
      Fintype.card Ω * Fintype.card V + (Fintype.card V - 1) * (2 * Fintype.card Ω) := by
    rw [← add_sum_erase _ _ (mem_univ 0),ite_eq_left rfl]
    have hu : (∑ x ∈ univ.erase (0:V), if x = 0 then (Fintype.card Ω : ℤ) * Fintype.card V
        else 2 * Fintype.card Ω) = ∑ _x ∈ univ.erase (0:V), 2 * (Fintype.card Ω : ℤ) :=
      sum_congr rfl fun _ hx => ite_eq_right (mem_erase.mp hx).1
    rw [hu,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  rw [hx] at hh
  zify
  linarith

end Nilsson.ShaBase
end
