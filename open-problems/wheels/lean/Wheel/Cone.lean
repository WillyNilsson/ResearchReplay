import Wheel.Imports

/-!
A self-contained diameter-cone estimate in three-space.  A nonzero
nonnegative combination of directions at x can be normalized and used
as an additional diameter direction, without increasing the diameter.
-/

namespace Wheel

abbrev Pt := EuclideanSpace ℝ (Fin 3)
open scoped RealInnerProductSpace

/-- Two closed arcs do not meet, even after antipodal identification. -/
def Apart (a b c d : Pt) : Prop :=
  ∀ s t u v : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u → 0 ≤ v →
    0 < s+t → 0 < u+v →
    (s • a + t • b ≠ u • c + v • d) ∧
    (s • a + t • b ≠ -(u • c + v • d))

theorem Apart.flip {a b c d : Pt} (h : Apart a b c d) : Apart b a c d := by
  intro s t u v hs ht hu hv hst huv
  rw [add_comm (s • b)]
  exact h t s u v ht hs hu hv (by linarith) huv

theorem Apart.swap {a b c d : Pt} (h : Apart a b c d) : Apart c d a b := by
  intro s t u v hs ht hu hv hst huv
  obtain ⟨h₁,h₂⟩ := h u v s t hu hv hs ht huv hst
  exact ⟨Ne.symm h₁, fun eq => h₂ (by rw [eq, neg_neg])⟩

theorem Apart.left {a b c d : Pt} (h : Apart a b c d) : a ≠ c ∧ a ≠ -c := by
  simpa using h 1 0 1 0 (by norm_num) (le_refl _) (by norm_num) (le_refl _)
    (by norm_num) (by norm_num)

section
variable {x a b q : Pt} {s t : ℝ}

theorem close_iff (ha : ‖a‖ = 1) :
    ‖(x-q)-a‖ ≤ 1 ↔ ‖x-q‖^2 ≤ 2*⟪x-q,a⟫ := by
  have h := norm_sub_sq_real (x-q) a
  rw [ha] at h
  constructor
  · intro h'
    nlinarith [norm_nonneg (x-q-a)]
  · intro h'
    nlinarith

theorem weighted (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hqa : ‖(x-q)-a‖ ≤ 1) (hqb : ‖(x-q)-b‖ ≤ 1) :
    (s+t) * ‖x-q‖^2 ≤ 2*⟪x-q,s • a + t • b⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left ((close_iff ha).1 hqa) hs,
    mul_le_mul_of_nonneg_left ((close_iff hb).1 hqb) ht]

theorem weighted_norm (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : ‖s • a + t • b‖ ≤ s+t := by
  apply (norm_add_le _ _).trans
  rw [norm_smul_of_nonneg hs, norm_smul_of_nonneg ht, ha, hb, mul_one, mul_one]

noncomputable def unitVec (a : Pt) := ‖a‖⁻¹ • a

theorem unitVec_unit (ha : 0 < ‖a‖) : ‖unitVec a‖ = 1 := by
  rw [unitVec, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne']

theorem unitVec_neg (a : Pt) : unitVec (-a) = -unitVec a := by
  simp [unitVec]

theorem weighted_normalize (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hpos : 0 < ‖s • a + t • b‖)
    (hqa : ‖(x-q)-a‖ ≤ 1) (hqb : ‖(x-q)-b‖ ≤ 1) :
    ‖(x-q)-unitVec (s • a + t • b)‖ ≤ 1 := by
  rw [close_iff (unitVec_unit hpos), unitVec, real_inner_smul_right]
  have hw := (mul_le_mul_of_nonneg_right (weighted_norm ha hb hs ht) (sq_nonneg ‖x-q‖)).trans
    (weighted ha hb hs ht hqa hqb)
  rw [← mul_assoc, mul_comm 2, mul_assoc]
  exact (le_inv_mul_iff₀ hpos).2 hw

theorem opposite_tight {x y n : Pt} (hn : ‖n‖=1) (hxy : ‖x-y‖ ≤ 1)
    (h : ‖(y-(x-n))-(-n)‖ ≤ 1) : x-y=n := by
  have h' : ‖(x-y)-(n+n)‖ ≤ 1 := by
    rwa [show x-y-(n+n) = -((y-(x-n))-(-n)) by abel, norm_neg]
  have h1 := norm_sub_sq_real (x-y) (n+n)
  rw [inner_add_right, norm_add_sq_real n n, real_inner_self_eq_norm_sq, hn] at h1
  have h2 := norm_sub_sq_real (x-y) n
  rw [hn] at h2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (x-y-(n+n)), norm_nonneg (x-y)]

end
end Wheel

