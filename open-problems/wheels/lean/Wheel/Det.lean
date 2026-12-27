import Wheel.Cone

namespace Wheel
open scoped RealInnerProductSpace
noncomputable section

def det (a b c : Pt) : ℝ :=
  a 0*(b 1*c 2-b 2*c 1)+a 1*(b 2*c 0-b 0*c 2)+a 2*(b 0*c 1-b 1*c 0)

theorem det_cycle (a b c : Pt) : det a b c = det b c a := by
  unfold det
  ring

theorem det_swap (a b c : Pt) : det b a c = -det a b c := by
  unfold det
  ring

theorem det_neg₁ (a b c : Pt) : det (-a) b c = -det a b c := by
  simp [det]; ring

theorem det_neg₂ (a b c : Pt) : det a (-b) c = -det a b c := by
  simp [det]; ring

theorem det_neg₃ (a b c : Pt) : det a b (-c) = -det a b c := by
  simp [det]; ring

theorem det_shift (a b c d : Pt) (t : ℝ) :
    det (a+t • b) c d = det a c d + t * det b c d := by
  simp [det]; ring

theorem ip_coords (a b : Pt) : ⟪a,b⟫ = a 0*b 0+a 1*b 1+a 2*b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem lagrange (a b : Pt) :
    (det (EuclideanSpace.single 0 1) a b)^2 +
    (det (EuclideanSpace.single 1 1) a b)^2 +
    (det (EuclideanSpace.single 2 1) a b)^2 =
    ‖a‖^2 * ‖b‖^2 - ⟪a,b⟫^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ip_coords, ip_coords, ip_coords]
  simp [det, EuclideanSpace.single_apply]
  ring

theorem det_exists {a b : Pt} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hne : a≠b) (hneg : a≠ -b) : ∃ r : Pt, det r a b ≠ 0 := by
  by_contra! h
  have H := lagrange a b
  rw [h, h, h, ha, hb] at H
  have h1 := norm_sub_sq_real a b
  have h2 := norm_sub_sq_real a (-b)
  rw [ha,hb] at h1
  rw [ha,norm_neg,hb,inner_neg_right] at h2
  have he : ⟪a,b⟫=1 ∨ ⟪a,b⟫= -1 := by
    have := mul_eq_zero.mp (show (⟪a,b⟫-1)*(⟪a,b⟫+1)=0 by linarith)
    rcases this with H'|H'
    · left; linarith
    · right; linarith
  rcases he with he | he
  · nlinarith [norm_sub_pos_iff.mpr hne]
  · nlinarith [norm_sub_pos_iff.mpr hneg]

/-- Bracket relation encoding an intersection in projective space. -/
theorem four (a b c d : Pt) :
    det a b c • d - det a b d • c + det c d a • b - det c d b • a = 0 := by
  ext i
  fin_cases i <;> simp [det] <;> ring

set_option maxHeartbeats 800000 in
theorem plucker (a b c d r : Pt) :
    det r a b * det c d r =
      det b r c * det r a d - det b r d * det r a c := by
  unfold det
  ring

end
end Wheel

