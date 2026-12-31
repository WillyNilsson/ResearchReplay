module

public import Nilsson.SplitBasic
import Mathlib.Tactic.Ring

/-! Any nondegenerate diagonal binary form over a finite field
represents every scalar, by a strict half-size argument. -/

@[expose] public section
noncomputable section
namespace Nilsson.Split
open Finset
open scoped Classical

variable {k : Type*} [Field k]

theorem half [Fintype k] (f : k → k)
    (h : ∀ a b, f a = f b → a = b ∨ a = -b) :
    Fintype.card k < 2 * #(univ.image f) := by
  let g := Function.invFun f
  let s := (univ.image f).image g
  let u := s.image Neg.neg
  have hm (x : k) : g (f x) ∈ s := mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
  have hg (x : k) : x = g (f x) ∨ x = -(g (f x)) :=
    h _ _ (Function.invFun_eq ⟨x,rfl⟩).symm
  have hu : s ∪ u = univ := by
    apply eq_univ_of_forall
    intro x
    rcases hg x with h₁|h₂
    · exact mem_union_left _ (h₁.symm ▸ hm x)
    exact mem_union_right _ (mem_image.mpr ⟨_,hm x,h₂.symm⟩)
  have hz : (0 : k) ∈ s := by
    have hg₀ : g (f 0) = 0 := by
      rcases hg 0 with h₁|h₂
      · exact h₁.symm
      simpa using h₂.symm
    exact hg₀ ▸ hm 0
  have hsu : 0 < #(s ∩ u) := card_pos.mpr
    ⟨0,mem_inter.mpr ⟨hz,mem_image.mpr ⟨0,hz,neg_zero⟩⟩⟩
  have hs : #s ≤ #(univ.image f) := card_image_le
  have ht : #u ≤ #s := card_image_le
  have he := card_union_add_card_inter s u
  rw [hu,card_univ] at he
  omega

theorem binary [Finite k] (a b t : k) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : k, a*x^2 + b*y^2 = t := by
  let := Fintype.ofFinite k
  let f (x : k) := a*x^2
  let g (x : k) := t - b*x^2
  have hf := half f (fun _ _ h => sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ha h))
  have hg := half g (fun _ _ h =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hb (sub_right_injective h)))
  have he := card_union_add_card_inter (univ.image f) (univ.image g)
  have hu := card_le_univ (univ.image f ∪ univ.image g)
  have hm : 0 < #(univ.image f ∩ univ.image g) := by omega
  obtain ⟨u,hu⟩ := card_pos.mp hm
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_inter.mp hu).1
  obtain ⟨y,_,hy⟩ := mem_image.mp (mem_inter.mp hu).2
  exact ⟨x,y,eq_sub_iff_add_eq.mp hy.symm⟩

end Nilsson.Split
end
