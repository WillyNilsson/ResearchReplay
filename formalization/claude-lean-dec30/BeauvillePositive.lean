import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Formalization of the positive solutions of the 4x4 eigenvector system from the
-- "Two limits" subsection of `inputs/beauville.tex`.
-- The system is solved in closed form. Every positive solution satisfies
--   v = (1+2x) u,  w = 4(1+x) u,  t = 4(1+x)(1+2x) u,  u = 16 s x (1+x)^2 u.
-- This gives existence iff 16 s x (1+x)^2 = 1, and the solutions form one open ray.
-- The crossing function s ↦ 16 s x (1+x)^2 is strictly increasing in s.
-- This is proved by direct differences and an exact difference quotient.
-- The Perron pairing argument of the manuscript is not formalized.
-- We formalize only the explicit linear system and its crossing function.

namespace BeauvillePositive

/-- The 4x4 system u=2sx(w+t), v=2xu+2sx(w+t), w=2(u+v), t=2(wx+u+v). -/
def Sys (s x u v w t : ℝ) : Prop :=
  u = 2*s*x*(w+t) ∧ v = 2*x*u + 2*s*x*(w+t) ∧ w = 2*(u+v) ∧ t = 2*(w*x+u+v)

/-- The crossing function in `s`. -/
def F (s x : ℝ) : ℝ := 16*s*x*(1+x)^2

-- Scope: for x, s > 0 we characterize all positive solutions exactly.
-- They exist iff 16 s x (1+x)^2 = 1.
-- In that case they are exactly the points of the ray r·(1, 1+2x, 4(1+x), 4(1+x)(1+2x)), r > 0.
theorem positive_solution_iff (s x u v w t : ℝ) (hx : 0 < x) (_hs : 0 < s) :
    (Sys s x u v w t ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < t) ↔
      (16*s*x*(1+x)^2 = 1 ∧ ∃ r > 0, u = r ∧ v = r*(1+2*x) ∧ w = r*(4*(1+x)) ∧
        t = r*(4*(1+x)*(1+2*x))) := by
  constructor
  · rintro ⟨⟨hu, hv, hw, ht⟩, hu0, _hv0, _hw0, _ht0⟩
    have hv' : v = (1+2*x)*u := by linear_combination hv - hu
    have hw' : w = 4*(1+x)*u := by linear_combination hw + 2*hv'
    have ht' : t = 4*(1+x)*(1+2*x)*u := by
      linear_combination ht + 2*x*hw' + 2*hv'
    have hkey : (16*s*x*(1+x)^2 - 1)*u = 0 := by
      linear_combination (-1)*hu - 2*s*x*(hw' + ht')
    have hc : 16*s*x*(1+x)^2 = 1 := by
      rcases mul_eq_zero.mp hkey with h | h
      · linarith
      · exact absurd h (ne_of_gt hu0)
    refine ⟨hc, u, hu0, rfl, ?_, ?_, ?_⟩
    · linear_combination hv'
    · linear_combination hw'
    · linear_combination ht'
  · rintro ⟨hc, r, hr, hu, hv, hw, ht⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · linear_combination hu - 2*s*x*(hw + ht) + (-r)*hc
    · linear_combination hv - 2*x*hu - 2*s*x*(hw + ht) + (-r)*hc
    · linear_combination hw - 2*hu - 2*hv
    · linear_combination ht - 2*x*hw - 2*hu - 2*hv
    · rw [hu]; exact hr
    · rw [hv]; exact mul_pos hr (by linarith)
    · rw [hw]; exact mul_pos hr (by linarith)
    · rw [ht]; exact mul_pos hr (mul_pos (by linarith) (by linarith))

-- Scope: existence of a positive solution is equivalent to 16 s x (1+x)^2 = 1.
theorem exists_positive_solution_iff (s x : ℝ) (hx : 0 < x) (hs : 0 < s) :
    (∃ u v w t : ℝ, Sys s x u v w t ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < t) ↔
      16*s*x*(1+x)^2 = 1 := by
  constructor
  · rintro ⟨u, v, w, t, h⟩
    exact ((positive_solution_iff s x u v w t hx hs).mp h).1
  · intro hc
    refine ⟨1, 1*(1+2*x), 1*(4*(1+x)), 1*(4*(1+x)*(1+2*x)), ?_⟩
    exact (positive_solution_iff s x _ _ _ _ hx hs).mpr
      ⟨hc, 1, by norm_num, rfl, rfl, rfl, rfl⟩

-- Scope: strict monotonicity of the crossing function in s, by a direct difference.
theorem F_strict_mono (x s₁ s₂ : ℝ) (hx : 0 < x) (h : s₁ < s₂) : F s₁ x < F s₂ x := by
  have hc : 0 < 16*x*(1+x)^2 := by
    have := mul_pos hx (pow_pos (by linarith : (0:ℝ) < 1+x) 2)
    linarith
  have hd : F s₂ x - F s₁ x = 16*x*(1+x)^2*(s₂ - s₁) := by unfold F; ring
  have := mul_pos hc (sub_pos.mpr h)
  linarith

-- Scope: the exact difference quotient in s is the positive constant 16 x (1+x)^2.
theorem F_diff_quotient (x s h : ℝ) (hh : h ≠ 0) :
    (F (s+h) x - F s x) / h = 16*x*(1+x)^2 := by
  rw [show F (s+h) x - F s x = 16*x*(1+x)^2*h by unfold F; ring]
  rw [mul_div_assoc, div_self hh, mul_one]

-- Scope: the difference quotient in s is strictly positive for x > 0.
theorem F_diff_quotient_pos (x s h : ℝ) (hx : 0 < x) (hh : h ≠ 0) :
    0 < (F (s+h) x - F s x) / h := by
  rw [F_diff_quotient x s h hh]
  have := mul_pos hx (pow_pos (by linarith : (0:ℝ) < 1+x) 2)
  linarith

end BeauvillePositive

#print axioms BeauvillePositive.positive_solution_iff
#print axioms BeauvillePositive.exists_positive_solution_iff
#print axioms BeauvillePositive.F_strict_mono
#print axioms BeauvillePositive.F_diff_quotient
#print axioms BeauvillePositive.F_diff_quotient_pos
