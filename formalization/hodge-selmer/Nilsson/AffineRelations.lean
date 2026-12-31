module

public import Nilsson.AffineProjection
import Mathlib.Tactic.Abel

/-!
Cubical boundaries of degree two remove the unused vertical entries
on the horizontal generators. These relations lift to the full exterior
complex because the two shear actions commute.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m : ℕ}

theorem top_horizontal (i j : Fin m) (x : D m) :
    coeff (full o (f j)) (dg i x) = 0 := by
  have eo : (φ o).comp (G i) = φ o := rfl
  rw [two_G,eo,pull_f]
  split <;> simp [two_right]

theorem top_vertical (i s : Fin m) (x : D m) :
    coeff (full o (h s)) (dg i x) =
      if i.val+1 = s.val then coeff (full o (f i)) x else 0 := by
  have eo : (φ o).comp (G i) = φ o := rfl
  rw [two_G,eo,pull_h,two_full]
  split_ifs <;> simp only [add_zero,two_right,two_u] <;> abel

theorem lead_shift (i s : Fin m) (his : i.val+1 = s.val) (x : D m) :
    leadingPart (dg i x) = coeff (full o (f i)) x • term (full o (h s)) := by
  have eq (a : Fin m) : i.val + 1 = a.val ↔ s = a := by omega
  simp only [leadingPart,horizontalPart,verticalPart,top_horizontal,zero_smul,top_vertical,
    eq, Finset.sum_const_zero, zero_add]
  simp [ite_smul]

theorem lead_other (i j : Fin m) (hij : i ≠ j) :
    dg j (term (full o (f i))) ∈ filtration m 1 := by
  let x := dg j (term (full o (f i)))
  have he : leadingPart x = 0 := by
    simp [x,leadingPart,horizontalPart,verticalPart,top_horizontal,top_vertical,
      coordinate (f j) _ rfl,Ne.symm hij]
  have hx := reconstruct x
  rwa [he,sub_zero] at hx

theorem shear_fixed_delta (i j : Fin m) (x : Letter m) :
    G i (G j (e x) - e x) = G j (e x) - e x ∨ x = o := by
  cases x with
  | o => exact Or.inr rfl
  | h l => left; simp
  | u l => left; rw [G_u]; split <;> simp
  | f l =>
    left
    by_cases h : j = l
    · subst l
      by_cases hj : j.val+1 < m
      · rw [G_f_next j ⟨_,hj⟩ rfl]; simp
      · rw [G_f_last j (by omega)]; simp
    rw [G_f_other j l h]; simp

theorem commuting (i j : Fin m) (hij : i ≠ j) :
    (G i).comp (G j) = (G j).comp (G i) := by
  apply LinearMap.ext_on (Pi.basisFun ℚ (Letter m)).span_eq
  rintro _ ⟨l,rfl⟩
  have he : (Pi.basisFun ℚ (Letter m)) l = e l := by simp [e,Pi.basisFun_apply]
  rw [he,LinearMap.comp_apply,LinearMap.comp_apply]
  by_cases h : l = o
  · subst l
    simp only [G_o,map_add,G_f_other _ _ hij,G_f_other _ _ (Ne.symm hij)]
    abel
  have hi := (shear_fixed_delta i j l).resolve_right h
  have hj := (shear_fixed_delta j i l).resolve_right h
  rw [map_sub] at hi hj
  rw [eq_add_of_sub_eq hi,eq_add_of_sub_eq hj]
  abel

theorem commuting_dg (i j : Fin m) (hij : i ≠ j) (x : D m) :
    dg i (dg j x) = dg j (dg i x) := by
  have he := congrArg (exteriorPower.map (m+2) (R := ℚ)) (commuting i j hij)
  rw [map_comp,map_comp] at he
  have eq := DFunLike.congr_fun he x
  simp only [LinearMap.comp_apply] at eq
  simp only [dg,LinearMap.sub_apply,LinearMap.id_apply,map_sub,eq]
  abel

/-- A vertical tangent hₛ on gⱼ disappears when s is neither the
first position nor j+1. This is the lifted cubical two-face relation. -/
theorem unused (j s : Fin m) (hs : ¬ (s.val = 0 ∨ s.val = j.val+1)) :
    dg j (term (full o (h s))) ∈ nulls m := by
  let i := prev s
  have hi : i.val = s.val-1 := rfl
  have his : i.val+1 = s.val := by omega
  have hij : i ≠ j := by omega
  let x := term (full o (f i))
  have he : dg i x - term (full o (h s)) ∈ filtration m 1 := by
    have hu := reconstruct (dg i x)
    have h1 : coeff (full o (f i)) x = 1 := coeff_self (top_injective i)
    rwa [lead_shift i s his,h1,one_smul] at hu
  have hv := null_G j he
  rw [map_sub, commuting_dg _ _ (Ne.symm hij)] at hv
  have hz : dg i (dg j x) ∈ nulls m := null_G i (lead_other _ _ hij)
  have hc := (nulls m).sub_mem hz hv
  rwa [sub_sub_cancel] at hc

end Nilsson.Affine
