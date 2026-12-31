module

public import Nilsson.ConePolar
public import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring

/-! If the polar rank is one, split off the radical and
show that the remaining scalar character is nontrivial. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical

variable {k ι : Type*} [Field k]
  (χ : AddChar (Matrix ι ι k) ℂ)

def combine (x : ι → k) (p : k × radical χ) := p.1 • x + p.2.val

theorem combine_inj (x : ι → k) (hx : x ∉ radical χ) : Function.Injective (combine χ x) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ he
  change a • x + u.val = b • x + v.val at he
  have ha : a = b := by
    by_contra hn
    have hh : (a-b) • x = v.val - u.val := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add,he,add_comm]
    have hm : (a-b) • x ∈ radical χ := hh.symm ▸ (radical χ).sub_mem v.property u.property
    have h := (radical χ).smul_mem (a-b)⁻¹ hm
    rw [inv_smul_smul₀ (sub_ne_zero.mpr hn)] at h
    exact hx h
  subst b
  exact Prod.ext rfl (Subtype.ext (add_left_cancel he))

variable [Fintype k] [Fintype ι]

theorem combine_bijective (x : ι → k) (hx : x ∉ radical χ)
    (hd : finrank k (radical χ) + 1 = finrank k (ι → k)) :
    Function.Bijective (combine χ x) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨combine_inj χ x hx,?_⟩
  rw [Fintype.card_prod,Module.card_eq_pow_finrank (K := k) (V := radical χ),
    Module.card_eq_pow_finrank (K := k) (V := ι → k),← hd,pow_succ']

theorem detects_line (x : ι → k) (hx : x ∉ radical χ)
    (hd : finrank k (radical χ) + 1 = finrank k (ι → k)) :
    ∃ a : k, χ (a • vecMulVec x x) ≠ 1 := by
  by_contra! h
  apply hx
  intro y
  obtain ⟨⟨a,u⟩,rfl⟩ := (combine_bijective χ x hx hd).2 y
  have hu : χ (polar u.val x) = 1 := u.property _
  have he : polar x (a • x + u.val) = (a+a) • vecMulVec x x + polar u.val x := by
    rw [polar,vecMulVec_add,add_vecMulVec,smul_vecMulVec,vecMulVec_smul,
      add_add_add_comm,← add_smul,polar,add_comm (vecMulVec x u.val)]
  change χ (polar x (a • x + u.val)) = 1
  rw [he,χ.map_add_eq_mul,h,hu,one_mul]

end Nilsson.Cone
end
