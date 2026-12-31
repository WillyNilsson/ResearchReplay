module

public import Nilsson.KugaAngle
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The ordinary angle can be chosen freely over a quadratically closed
field. The two square roots are compatible after the sign choice. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem Circle.ext {u v : Circle K} (hc : u.c = v.c) (hs : u.s = v.s) : u = v := by
  cases u
  cases v
  cases hc
  cases hs
  rfl

theorem half_angle (hsq : ∀ a : K, IsSquare a) (t : Circle K) :
    ∃ r : Circle K, doubleAngle r = t := by
  obtain ⟨x,hx⟩ := hsq ((1+t.c)/2)
  obtain ⟨y,hy⟩ := hsq ((1-t.c)/2)
  have he : x*x+y*y = 1 := by rw [← hx,← hy]; ring
  have hc : x*x-y*y = t.c := by rw [← hx,← hy]; ring
  have hs : (2*x*y)^2 = t.s^2 := by
    calc
      _ = 4*(x*x)*(y*y) := by ring
      _ = 1 - t.c*t.c := by rw [← hx,← hy]; ring
      _ = t.s^2 := by rw [← t.norm]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact ⟨⟨x,y,he⟩,Circle.ext hc h⟩
  · refine ⟨⟨x,-y,by rw [neg_mul_neg,he]⟩,Circle.ext ?_ ?_⟩
    · change x*x-(-y)*(-y) = t.c
      rw [neg_mul_neg,hc]
    · change 2*x*(-y) = t.s
      rw [mul_neg,h,neg_neg]

theorem double_surjective [IsAlgClosed K] : Function.Surjective (doubleAngle (K:=K)) :=
  half_angle IsAlgClosed.isSquare

end Nilsson.Kuga

