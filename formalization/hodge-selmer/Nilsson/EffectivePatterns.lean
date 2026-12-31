module

public import Nilsson.EffectiveLevel

/-!
# Detecting all sign patterns by independent square classes

No Galois action on a multiquadratic field is chosen. The finite
conjugation group is used through its sign characters, including the
common conjugation element and their multiplicative relations.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective.Signs

open Finset
open scoped Classical

variable {I H : Type*} [AddGroup H] (S : Signs I H)

def Relation (F : Finset I) : Prop := ∀ g, ∏ i ∈ F, S.ε i g = 1

def Independent : Prop := ∀ F, S.Relation F → F = ∅

theorem at_zero (i : I) : S.ε i 0 = 1 := by
  have he := S.add i 0 0
  rcases S.sign i 0 with h|h
  · exact h
  norm_num [h] at he

theorem even {F : Finset I} (h : S.Relation F) (c : H) (hc : ∀ i, S.ε i c = -1) :
    Even F.card := by
  have he := h c
  rw [← neg_one_pow_eq_one_iff_even (show (-1:ℝ) ≠ 1 by norm_num)]
  simpa only [hc,prod_const] using he

theorem size {F : Finset I} (h : S.Relation F) (hn : F.Nonempty)
    (c : H) (hc : ∀ i, S.ε i c = -1) : 4 ≤ F.card := by
  obtain ⟨k,hk⟩ := S.even h c hc
  have hp := card_pos.mpr hn
  by_contra ht
  have hb : F.card = 2 := by omega
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hb
  apply hij
  apply S.distinct
  funext g
  have he := h g
  rw [prod_pair hij] at he
  rcases S.sign i g with hi|hi <;> rcases S.sign j g with hj|hj <;> norm_num [hi,hj] at he <;> norm_num [hi,hj]

variable [Fintype H]

theorem cancel {F : Finset I} (hn : ¬S.Relation F) :
    ∑ g, ∏ i ∈ F, S.ε i g = 0 := by
  obtain ⟨h,hh⟩ := not_forall.mp hn
  let f := fun g => ∏ i ∈ F, S.ε i g
  have hc : (∑ g, f g) * f h = ∑ g, f g := by
    rw [sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight h)
    intro g
    change f g * f h = f (g+h)
    simp only [f,S.add,prod_mul_distrib]
  by_contra hz
  exact hh (mul_left_cancel₀ hz (hc.trans (mul_one _).symm))

theorem patterns (h : S.Independent) (F : Finset I) (p : I → ℝ)
    (hp : ∀ i, p i = 1 ∨ p i = -1) : ∃ g, ∀ i ∈ F, S.ε i g = p i := by
  have he : ∑ g, ∏ i ∈ F, (1+p i*S.ε i g) = (Fintype.card H:ℝ) := by
    simp_rw [prod_one_add]
    rw [sum_comm, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset F))]
    · simp
    intro T _ ht
    simp only [prod_mul_distrib,← mul_sum,S.cancel (fun ha => ht (h T ha)),mul_zero]
  by_contra! hf
  have hz (g : H) : ∏ i ∈ F, (1+p i*S.ε i g) = 0 := by
    obtain ⟨i,hi,hn⟩ := hf g
    apply prod_eq_zero hi
    rcases hp i with h₁|h₁ <;> rcases S.sign i g with h₂|h₂ <;> norm_num [h₁,h₂] at hn <;> norm_num [h₁,h₂]
  rw [sum_eq_zero (fun g _ => hz g)] at he
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card H:ℝ) ≠ 0) he.symm

variable [Fintype I]

theorem unrestricted (h : S.Independent) (m : I → ℝ) :
    S.level m = ∑ i, |m i| := by
  apply le_antisymm
  · obtain ⟨g,hg⟩ := S.attained m
    rw [hg,exponent]
    refine (abs_sum_le_sum_abs ..).trans ?_
    apply sum_le_sum
    intro i _
    rcases S.sign i g with e|e <;> simp [e]
  let p := fun i => if 0 ≤ m i then (1:ℝ) else -1
  obtain ⟨g,hg⟩ := S.patterns h univ p (fun i => by unfold p; split <;> simp)
  have he : S.exponent m g = ∑ i, |m i| := by
    apply sum_congr rfl
    intro i hi
    rw [hg i hi]
    unfold p
    split
    · exact (mul_one _).trans (abs_of_nonneg (by assumption)).symm
    · rw [mul_neg_one,abs_of_neg (by linarith)]
  exact he ▸ (le_abs_self (S.exponent m g)).trans (S.le_level _ g)

omit [Fintype H] in
theorem at_most_three (small : Fintype.card I ≤ 3) (c : H)
    (hc : ∀ i, S.ε i c = -1) : S.Independent := by
  intro F h
  by_contra hn
  have hb := S.size h (nonempty_iff_ne_empty.mpr hn) c hc
  have ht := F.card_le_univ
  omega

end Nilsson.Effective.Signs

#print axioms Nilsson.Effective.Signs.patterns
#print axioms Nilsson.Effective.Signs.unrestricted
#print axioms Nilsson.Effective.Signs.at_most_three
