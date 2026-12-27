import Wheel.Det
import Wheel.Config

namespace Wheel
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000 in
theorem gram3 (u v w : Pt) :
    (det u v w)^2 = ‖u‖^2 * ‖v‖^2 * ‖w‖^2 + 2*⟪u,v⟫*⟪v,w⟫*⟪u,w⟫ -
      ‖u‖^2 * ⟪v,w⟫^2 - ‖v‖^2 * ⟪u,w⟫^2 - ‖w‖^2 * ⟪u,v⟫^2 := by
  simp only [← real_inner_self_eq_norm_sq, ip_coords, det]
  ring

theorem orthImpossible {u v a b : Pt}
    (hu : 0<‖u‖) (hv : 0<‖v‖) (ha : 3≤‖a‖^2) (hb : 3≤‖b‖^2)
    (huv : ⟪u,v⟫=0) (hua : ⟪u,a⟫=0) (hva : ⟪v,a⟫=0)
    (hub : ⟪u,b⟫=0) (hvb : ⟪v,b⟫=0) (hab : ⟪a,b⟫=2) : False := by
  have H := gram3 u v a
  rw [huv,hua,hva] at H
  have hn : det u v a ≠ 0 := by
    intro h
    rw [h] at H
    have ha' : 0 < ‖a‖^2 := by linarith
    linarith [show 0 < ‖u‖^2 * ‖v‖^2 * ‖a‖^2 from
      mul_pos (mul_pos (pow_pos hu _) (pow_pos hv _)) ha']
  have h1 := congrArg (fun x : Pt => ⟪x,a⟫) (four u v a b)
  have h2 := congrArg (fun x : Pt => ⟪x,b⟫) (four u v a b)
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inner_zero_left, hua,hva,hub,hvb,real_inner_comm a b,hab] at h1 h2
  have h3 : det u v a * (‖a‖^2 * ‖b‖^2 - 4) = 0 := by
    linarith [congrArg (fun x : ℝ => x*‖a‖^2) h2]
  have h4 := (mul_eq_zero.mp h3).resolve_left hn
  nlinarith [mul_le_mul ha hb (by norm_num) (sq_nonneg ‖a‖)]

theorem noSquare {u v a b : Pt}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (huv : u≠v) (hab : a≠b) (h₁ : ‖u-v‖≤1) (h₂ : ‖a-b‖≤1)
    (hua : ‖u-a‖=1) (hub : ‖u-b‖=1) (hva : ‖v-a‖=1) (hvb : ‖v-b‖=1) : False := by
  have hip (x y : Pt) (hx : ‖x‖=1) (hy : ‖y‖=1) (h : ‖x-y‖=1) :
      ⟪x,y⟫=1/2 := by
    have H := norm_sub_sq_real x y
    rw [hx,hy,h] at H
    linarith
  have hsum (x y : Pt) (hx : ‖x‖=1) (hy : ‖y‖=1) (h : ‖x-y‖≤1) :
      3≤‖x+y‖^2 := by
    have H := norm_sub_sq_real x y
    rw [hx,hy] at H
    rw [norm_add_sq_real,hx,hy]
    nlinarith [norm_nonneg (x-y)]
  have h₃ := hip u a hu ha hua
  have h₄ := hip u b hu hb hub
  have h₅ := hip v a hv ha hva
  have h₆ := hip v b hv hb hvb
  apply orthImpossible (norm_sub_pos_iff.mpr huv) (norm_sub_pos_iff.mpr hab)
    (hsum u v hu hv h₁) (hsum a b ha hb h₂) <;>
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_comm u v,real_inner_comm a b,
      real_inner_comm u a,real_inner_comm u b,real_inner_comm v a,real_inner_comm v b,
      h₃,h₄,h₅,h₆,hu,hv,ha,hb] <;> norm_num

namespace Config
variable {V : Type*} (C : Config V)

theorem no_square {x u v a b : V}
    (hu : C.E u x) (hv : C.E v x) (ha : C.E a x) (hb : C.E b x)
    (huv : u≠v) (hab : a≠b) (hua : C.E u a) (hub : C.E u b)
    (hva : C.E v a) (hvb : C.E v b) : False := by
  apply noSquare hu hv ha hb
  · exact fun eq => huv (C.inj (sub_left_inj.mp eq))
  · exact fun eq => hab (C.inj (sub_left_inj.mp eq))
  all_goals simp only [dir, sub_sub_sub_cancel_right]
  · exact C.small _ _
  · exact C.small _ _
  · exact hua
  · exact hub
  · exact hva
  · exact hvb

end Config

end Wheel

