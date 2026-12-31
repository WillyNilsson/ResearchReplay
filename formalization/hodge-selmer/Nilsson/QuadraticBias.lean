module

public import Nilsson.AllDigits

/-!
Sharp binary quadratic bias by one exact correlation. The mixed
identity at the origin suffices for arbitrary functions.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Digits

open Finset Module
open scoped BigOperators fwdDiff Classical

variable {E D : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [Fintype D]

theorem character_zero (a : E →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    (𝔼 s, ZMod.stdAddChar (a s)) = 0 := by
  obtain ⟨x,hx⟩ : ∃ x, a x ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  let c := ZMod.stdAddChar (a x)
  have hc : c ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := 2)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne hx
  have he : (𝔼 s, ZMod.stdAddChar (a s)) * c = 𝔼 s, ZMod.stdAddChar (a s) := by
    rw [expect_mul]
    apply Fintype.expect_equiv (Equiv.addRight x)
    intro s
    rw [Equiv.coe_addRight,map_add,AddChar.map_add_eq_mul]
  by_contra h
  exact hc (mul_left_cancel₀ h (he.trans (mul_one _).symm))

theorem quadratic_step (u : E → ZMod 2) (A : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (h : ∀ x y, u (x+y) - u x - (u y - u 0) = A x y) (x : E) :
    (avgChar 2 (Δ_[x] (fun s => ((u s).val : ℤ)))).re ≤
      if A x = 0 then (1 : ℝ) else 0 := by
  have he : avgChar 2 (Δ_[x] (fun s => ((u s).val : ℤ))) =
      (𝔼 s, ZMod.stdAddChar (A x s)) * ZMod.stdAddChar (u x - u 0) := by
    unfold avgChar
    rw [expect_mul]
    apply Finset.expect_congr rfl
    intro s _
    have hi : u (s+x) - u s = A x s + (u x - u 0) := by
      rw [add_comm s,← h]
      abel
    rw [fwdDiff,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,hi,AddChar.map_add_eq_mul]
  rw [he]
  split
  · next hx =>
    simp only [hx,LinearMap.zero_apply,AddChar.map_zero_eq_one,Fintype.expect_const,one_mul]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))
  · next hx => simp only [character_zero _ hx,zero_mul,Complex.zero_re,le_refl]

theorem kernel_density (A : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    (𝔼 x, if A x = 0 then (1 : ℝ) else 0) =
      ((2 : ℝ)^finrank (ZMod 2) (LinearMap.range A))⁻¹ := by
  have hk : Fintype.card (LinearMap.ker A) =
      (univ.filter fun x => A x = 0).card := by
    rw [Fintype.card_subtype]
    simp only [LinearMap.mem_ker]
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,← hk]
  rw [Module.card_eq_pow_finrank (K := ZMod 2),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := E),ZMod.card,
    ← LinearMap.finrank_range_add_finrank_ker A]
  push_cast
  rw [pow_add]
  field_simp


theorem quadratic_bias (u : E → ZMod 2) (A : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (h : ∀ x y, u (x+y) - u x - (u y - u 0) = A x y) :
    ‖𝔼 s, ZMod.stdAddChar (u s)‖^2 ≤
      ((2 : ℝ)^finrank (ZMod 2) (LinearMap.range A))⁻¹ := by
  let v := fun s => ((u s).val : ℤ)
  have he : (𝔼 s, ZMod.stdAddChar (u s)) = avgChar 2 v := by
    simp only [avgChar,v,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [he,bias_square,← kernel_density A]
  exact expect_le_expect fun x _ => quadratic_step u A h x

theorem quadratic_surjective (u : E → D → ZMod 2)
    (A : D → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (h : ∀ i x y, u (x+y) i - u x i - (u y i - u 0 i) = A i x y)
    (hr : ∀ a : D → ZMod 2, a ≠ 0 → 2 * Fintype.card D ≤
      finrank (ZMod 2) (LinearMap.range (∑ i, a i • A i))) :
    Function.Surjective u := by
  apply surjective_of_bias_bound
  intro a ha
  let f := fun x => ∑ i, a i * u x i
  have he (x y : E) : f (x+y) - f x - (f y - f 0) = (∑ i, a i • A i) x y := by
    simp only [f,← Finset.sum_sub_distrib,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,← mul_sub,h]
  have hb := quadratic_bias f _ he
  have hr' := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (hr a ha)
  have hs : ‖𝔼 s, fourierChar a (u s)‖^2 ≤ ((Fintype.card (D → ZMod 2) : ℝ)⁻¹)^2 := by
    rw [Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,inv_pow,← pow_mul,
      Nat.mul_comm]
    apply hb.trans
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) hr'
  exact le_of_sq_le_sq hs (by positivity)

end Nilsson.Digits
