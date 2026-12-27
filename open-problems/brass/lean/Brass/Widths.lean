import Brass.Imports

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

/-- If the width beats the axial intercept and the other intercept is
strictly below one, the shorter endpoint coordinate is small. -/
theorem short_end {p q a b : ℝ} (ha : 0 ≤ a) (hb : b < 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (w : a < |p-q|)
    (h : |p-q| ≤ b*(|p|+|q|)) :
    ∃ t : ℝ, (t=p ∨ t=q) ∧ |t| < 1-a := by
  have pos : 0 < |p|+|q| := by
    have := abs_sub p q
    linarith
  have l : |p-q| < |p|+|q| := by linarith [mul_lt_mul_of_pos_right hb pos]
  have lt1 := abs_le.mp hp
  have lt2 := abs_le.mp hq
  by_cases e : |p| < 1-a
  · exact ⟨p,.inl rfl,e⟩
  refine ⟨q,.inr rfl,?_⟩
  by_contra! h2
  push Not at e
  have hs := abs_lt.mp l
  rcases le_total 0 p with p0|p0 <;> rcases le_total 0 q with q0|q0
  · rw [abs_of_nonneg p0] at e hs
    rw [abs_of_nonneg q0] at h2 hs
    have : |p-q| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [abs_of_nonneg p0,abs_of_nonpos q0] at hs
    linarith
  · rw [abs_of_nonpos p0,abs_of_nonneg q0] at hs
    linarith
  · rw [abs_of_nonpos p0] at e hs
    rw [abs_of_nonpos q0] at h2 hs
    have : |p-q| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

theorem widths {a b p q r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (w1 : a < |p-q|) (w2 : b < |r-s|)
    (h1 : |p-q| ≤ b*(|p|+|q|)) (h2 : |r-s| ≤ a*(|r|+|s|))
    (cross : ∀ i j : ℝ, (i=p ∨ i=q) → (j=r ∨ j=s) →
      1-i*j ≤ a*(1+|j|) ∧ 1-i*j ≤ b*(1+|i|)) : 1 ≤ a := by
  by_contra! lt
  obtain ⟨j,hj,bj⟩ := short_end hb lt hr hs w2 h2
  have bl : b < 1 := by linarith [abs_nonneg j]
  obtain ⟨i,hi,ai⟩ := short_end ha bl hp hq w1 h1
  obtain ⟨e,f⟩ := cross i j hi hj
  have p := mul_lt_mul_of_pos_right ai (show 0 < 1+|j| by positivity)
  have q := mul_lt_mul_of_pos_right bj (show 0 < 1+|i| by positivity)
  have u := le_abs_self (i*j)
  rw [abs_mul] at u
  linarith

end Brass
