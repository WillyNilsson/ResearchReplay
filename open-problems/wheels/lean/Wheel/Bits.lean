import Wheel.Imports

namespace Wheel
open scoped Classical
noncomputable section

abbrev Bit := ZMod 2

def sg (t : ℝ) : Bit := if t < 0 then 1 else 0

theorem bit_self : ∀ a : Bit, a + a = 0 := by decide +kernel

theorem bit_sum : ∀ a b : Bit, a+b=0 ↔ a=b := by decide +kernel

theorem bit_diff : ∀ a b : Bit, a≠b → a+b=1 := by decide +kernel

theorem bit_toggle : ∀ a b : Bit, a+1+b+1=a+b := by decide +kernel

theorem bit_sq : ∀ a : Bit, a^2=a := by decide +kernel

theorem bit_neg : ∀ a : Bit, -a=a := by decide +kernel

theorem sg_neg {a : ℝ} (ha : a≠0) : sg (-a) = sg a+1 := by
  rcases ha.lt_or_gt with h|h
  · rw [sg,sg,if_pos h,if_neg (by linarith),bit_self]
  · rw [sg,sg,if_neg (not_lt.mpr h.le),if_pos (by linarith),zero_add]

theorem sg_sign {a b : ℝ} (h : sg a ≠ sg b) :
    (0 ≤ a ∧ b < 0) ∨ (a < 0 ∧ 0 ≤ b) := by
  simp only [sg] at h
  split_ifs at h <;> first | contradiction | (right; constructor <;> linarith) | (left; constructor <;> linarith)

theorem sg_mul {a b : ℝ} (ha : a≠0) (hb : b≠0) :
    sg (a*b) = sg a + sg b := by
  rcases ha.lt_or_gt with h|h <;> rcases hb.lt_or_gt with k|k
  · rw [sg,sg,sg,if_pos h,if_pos k,if_neg (not_lt.mpr (mul_pos_of_neg_of_neg h k).le),bit_self]
  · rw [sg,sg,sg,if_pos h,if_neg (not_lt.mpr k.le),if_pos (mul_neg_of_neg_of_pos h k),add_zero]
  · rw [sg,sg,sg,if_neg (not_lt.mpr h.le),if_pos k,if_pos (mul_neg_of_pos_of_neg h k),zero_add]
  · rw [sg,sg,sg,if_neg (not_lt.mpr h.le),if_neg (not_lt.mpr k.le),
        if_neg (not_lt.mpr (mul_pos h k).le),bit_self]

def same3 (x y z : Bit) : Bit := (1+x+y)*(1+y+z)

theorem same3_neg : ∀ x y z : Bit, x≠y → same3 x y z = 0 := by decide +kernel

theorem same3_inv : ∀ x y z : Bit, same3 (x+1) (y+1) (z+1) = same3 x y z :=
  by decide +kernel

theorem same3_rot : ∀ x y z : Bit, same3 y z x = same3 x y z := by decide +kernel

theorem same3_diff : ∀ a b c x y z : Bit,
    same3 a b c + same3 x y z =
    (b+y+(c+z))*(b+z)+(c+z+(a+x))*(c+x)+(a+x+(b+y))*(a+y) :=
  by decide +kernel

end
end Wheel

