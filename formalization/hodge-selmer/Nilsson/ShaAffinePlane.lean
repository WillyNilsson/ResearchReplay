module

public import Nilsson.ShaBaseParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The four-root module and its connecting map. We use the weighted
sum of the four points to recover the slope of an affine function. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]

structure Plane (E : Type*) [AddCommGroup E] [Module F E] [Fintype E] where
  e : Pairing E
  alt : Alt e
  perfect : ∀ x, (∀ y, e x y = 0) → x = 0
  four : Fintype.card E = 4

def slope (f : E → F) : E := ∑ t, f t • t

namespace Plane
variable (M : Plane E)

theorem symm (x y : E) : M.e x y = M.e y x := swap M.e M.alt x y

theorem zero_test (x : E) (hx : x ≠ 0) (t : E) : M.e x t = 0 ↔ t = 0 ∨ t = x := by
  have hn : M.e x ≠ 0 := fun h => hx (M.perfect x (fun y => DFunLike.congr_fun h y))
  have hs : Function.Surjective (M.e x) :=
    surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self F) hn
  have hd : finrank F E = 2 := by
    have hc : Nat.card E = 4 := Nat.card_eq_fintype_card.trans M.four
    rw [Module.natCard_eq_pow_finrank (K := F),
      show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]] at hc
    exact Nat.pow_right_injective (by decide : 1 < 2) hc
  have hr := (M.e x).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs,finrank_top,finrank_self,hd] at hr
  have he : ker (M.e x) = F ∙ x := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem ..).mpr (mem_ker.mpr (M.alt x))
    rw [finrank_span_singleton hx]
    omega
  rw [← mem_ker,he,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,rfl⟩
    rcases (show ∀ c : F, c = 0 ∨ c = 1 by decide) c with rfl|rfl <;> simp
  rintro (rfl|rfl)
  · exact ⟨0,zero_smul _ _⟩
  exact ⟨1,one_smul _ _⟩

theorem weighted (x : E) (hx : x ≠ 0) (f : E → F) :
    M.e x (slope f) + f 0 + f x = ∑ t, f t := by
  have hh (t : E) : f t * M.e x t + (if t = 0 then f t else 0) +
      (if t = x then f t else 0) = f t := by
    by_cases hz : t = 0
    · simp [hz,Ne.symm hx]
    by_cases ht : t = x
    · simp [ht,hx,M.alt x]
    have hn : M.e x t ≠ 0 := mt (M.zero_test x hx t).mp (not_or.mpr ⟨hz,ht⟩)
    have ho := (show ∀ c : F, c ≠ 0 → c = 1 by decide) _ hn
    simp [hz,ht,ho]
  have he := sum_congr (s₁ := univ) rfl (fun t _ => hh t)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at he
  simpa only [slope,map_sum,map_smul,smul_eq_mul] using he

def affine (b : F) (z : E) (t : E) := b + M.e t z

theorem sum_affine (b : F) (z : E) : ∑ t, M.affine b z t = 0 := by
  unfold affine
  rw [sum_add_distrib,sum_const,card_univ,M.four]
  have h : (4:ℕ) • b = 0 := by rw [nsmul_eq_mul,show ((4:ℕ):F) = 0 by decide,zero_mul]
  rw [h,zero_add]
  by_cases hz : z = 0
  · simp [hz]
  have he (t : E) : M.e t z + (if t = 0 then 1 else 0) + (if t = z then 1 else 0) = 1 := by
    rw [M.symm t z]
    by_cases ht : t = 0
    · simp [ht,Ne.symm hz]
    by_cases hu : t = z
    · simp [hu,hz,M.alt z]
    have hn : M.e z t ≠ 0 := mt (M.zero_test z hz t).mp (not_or.mpr ⟨ht,hu⟩)
    simp [ht,hu,(show ∀ c : F, c ≠ 0 → c = 1 by decide) _ hn]
  have hf := sum_congr (s₁ := univ) rfl (fun t _ => he t)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,M.four] at hf
  rw [add_assoc,show (1:F)+1 = 0 by decide,add_zero,nsmul_eq_mul,
    show ((4:ℕ):F) = 0 by decide,zero_mul] at hf
  exact hf

theorem recover (f : E → F) (even : ∑ t, f t = 0) : f = M.affine (f 0) (slope f) := by
  ext x
  by_cases hx : x = 0
  · simp [affine,hx]
  have h := M.weighted x hx f
  rw [even] at h
  exact (show ∀ a b c : F, a+b+c = 0 → c = b+a by decide) _ _ _ h

theorem slope_affine (b : F) (z : E) : slope (M.affine b z) = z := by
  have h := M.recover _ (M.sum_affine b z)
  apply sub_eq_zero.mp
  apply M.perfect
  intro t
  have he := congrFun h t
  simp only [affine,map_zero,LinearMap.zero_apply,add_zero,add_right_inj] at he
  rw [M.symm,map_sub,he,sub_self]

end Plane
end Nilsson.ShaBase
end
