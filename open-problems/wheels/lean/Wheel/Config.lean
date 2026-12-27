import Wheel.Cone

namespace Wheel
open scoped RealInnerProductSpace
variable {V : Type*}

structure Config (V : Type*) where
  p : V → Pt
  inj : Function.Injective p
  small : ∀ x y, ‖p x - p y‖ ≤ 1

namespace Config
variable (C : Config V) {x y u v w z : V}

noncomputable def dir (x y : V) := C.p x - C.p y
def E (x y : V) := ‖C.dir x y‖ = 1

theorem rev (x y : V) : C.dir y x = -C.dir x y := by
  simp [dir]

theorem symm (e : C.E x y) : C.E y x := by
  unfold E
  rwa [C.rev, norm_neg]

theorem ne (e : C.E x y) : x ≠ y := by
  rintro rfl
  simp [E,dir] at e

theorem close (x q u : V) : ‖(C.p x-C.p q)-C.dir x u‖ ≤ 1 := by
  rw [dir, sub_sub_sub_cancel_left]
  exact C.small _ _

theorem tight_extreme {s t : ℝ} {a b : Pt} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 < s+t) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (he : ‖s • a+t • b‖=s+t) :
    unitVec (s • a+t • b)=a ∨ unitVec (s • a+t • b)=b := by
  rcases hs.eq_or_lt with h | hs
  · subst s
    right
    simp only [zero_add] at hst
    simp [unitVec, norm_smul_of_nonneg ht, hb, inv_smul_smul₀ hst.ne']
  rcases ht.eq_or_lt with h | ht
  · subst t
    left
    simp [unitVec, norm_smul_of_nonneg hs.le, ha, inv_smul_smul₀ hs.ne']
  have h := norm_add_sq_real (s • a) (t • b)
  rw [he, norm_smul_of_nonneg hs.le, norm_smul_of_nonneg ht.le,
    ha, hb, real_inner_smul_left, real_inner_smul_right] at h
  have heq : ⟪a,b⟫=1 := by
    apply mul_left_cancel₀ (show s*t ≠ 0 by positivity)
    linarith
  have hab : a=b := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have H := norm_sub_sq_real a b
    rw [ha,hb,heq] at H
    nlinarith
  left
  subst b
  rw [← add_smul, unitVec, norm_smul_of_nonneg hst.le, ha, mul_one, inv_smul_smul₀ hst.ne']

theorem apart (hu : C.E x u) (hv : C.E x v) (hw : C.E y w) (hz : C.E y z)
    (hxy : x ≠ y) (hxw : x ≠ w) (huy : u ≠ y) (hvy : v ≠ y) :
    Apart (C.dir x u) (C.dir x v) (C.dir y w) (C.dir y z) := by
  intro s t i j hs ht hi hj hst hij
  let A := s • C.dir x u+t • C.dir x v
  let B := i • C.dir y w+j • C.dir y z
  have hxy' : 0 < ‖C.p x-C.p y‖ := norm_sub_pos_iff.mpr (C.inj.ne hxy)
  have hA : 0 < ⟪C.p x-C.p y,A⟫ := by
    have h := weighted hu hv hs ht (C.close x y u) (C.close x y v)
    change _ ≤ 2*⟪_,A⟫ at h
    linarith [show 0 < (s+t)*‖C.p x-C.p y‖^2 by positivity]
  constructor
  · intro eq
    change A=B at eq
    have h := weighted hw hz hi hj (C.close y x w) (C.close y x z)
    change _ ≤ 2*⟪_,B⟫ at h
    rw [show C.p y-C.p x = -(C.p x-C.p y) by abel, inner_neg_left, ← eq] at h
    exact (not_lt.mpr ((mul_nonneg hij.le (sq_nonneg _)).trans h)) (by linarith)
  · intro eq
    change A= -B at eq
    have hApos : 0 < ‖A‖ := by
      apply norm_pos_iff.mpr
      intro h
      simp [h] at hA
    have hBpos : 0 < ‖B‖ := by simpa [eq] using hApos
    have H (q : V) : ‖(C.p x-C.p q)-unitVec A‖ ≤ 1 :=
      weighted_normalize hu hv hs ht hApos (C.close x q u) (C.close x q v)
    have H' (q : V) : ‖(C.p y-(C.p x-unitVec A))-C.dir y q‖ ≤ 1 := by
      rw [dir, sub_sub_sub_cancel_left, show C.p q-(C.p x-unitVec A) =
        -((C.p x-C.p q)-unitVec A) by abel, norm_neg]
      exact H q
    have hy := weighted_normalize hw hz hi hj hBpos (H' w) (H' z)
    change ‖(C.p y-(C.p x-unitVec A))-unitVec B‖ ≤ 1 at hy
    rw [show unitVec B = -unitVec A by rw [eq, unitVec_neg, neg_neg]] at hy
    have hnorm := opposite_tight (unitVec_unit hApos) (C.small x y) hy
    have hW := weighted hu hv hs ht (C.close x w u) (C.close x w v)
    change (s+t)*_ ≤ 2*⟪_,A⟫ at hW
    have hunit := norm_sub_sq_real (C.p x-C.p w) (unitVec A)
    rw [unitVec_unit hApos, ← hnorm,
      show C.p x-C.p w-(C.p x-C.p y) = C.dir y w by unfold dir; abel,
      show ‖C.dir y w‖=1 from hw, hnorm, unitVec, real_inner_smul_right] at hunit
    have Hmul : 2*⟪C.p x-C.p w,A⟫ = ‖A‖ * ‖C.p x-C.p w‖^2 := by
      field_simp at hunit
      linarith
    have he : ‖A‖=s+t := by
      apply le_antisymm (weighted_norm hu hv hs ht)
      apply le_of_mul_le_mul_right _ (pow_pos (norm_sub_pos_iff.mpr (C.inj.ne hxw)) 2)
      exact hW.trans_eq Hmul
    rcases tight_extreme hs ht hst hu hv he with h|h
    · change unitVec A = C.p x-C.p u at h
      exact huy (C.inj (sub_right_inj.mp (h.symm.trans hnorm.symm)))
    · change unitVec A = C.p x-C.p v at h
      exact hvy (C.inj (sub_right_inj.mp (h.symm.trans hnorm.symm)))

end Config
end Wheel

