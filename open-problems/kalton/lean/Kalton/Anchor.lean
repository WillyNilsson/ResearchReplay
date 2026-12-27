import Kalton.Profiles

/-!
# Bounded anchor tests

The test at w compares both the norm and the distance to w. Allowing
a path via one extra point preserves the triangle inequality and makes
large anchors irrelevant on any fixed bounded set.
-/
noncomputable section
open Set Filter Topology
namespace Kalton.Profile
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} {U : Ultrafilter J}

def radius (P : Profile E) (w : E) := max 0 (P.F 0 - ‖w‖ / 5)

def pairDist (P Q : Profile E) (w : E) := max |P.F 0 - Q.F 0| |P.F w - Q.F w|

def anchor (P Q : Profile E) (w : E) :=
  min (pairDist P Q w) (radius P w + radius Q w)

theorem radius_pos (P : Profile E) (w : E) : 0 ≤ radius P w := le_max_left _ _

theorem radius_le (P : Profile E) (w : E) : radius P w ≤ P.F 0 :=
  max_le (P.nonneg _) (by linarith [norm_nonneg w])

theorem anchor_pos (P Q : Profile E) (w : E) : 0 ≤ anchor P Q w :=
  le_min (le_max_of_le_left (abs_nonneg _)) (add_nonneg (radius_pos P w) (radius_pos Q w))

theorem anchor_bound (P Q : Profile E) (w : E) : anchor P Q w ≤ P.F 0 + Q.F 0 :=
  (min_le_right _ _).trans (add_le_add (radius_le _ _) (radius_le _ _))

theorem anchor_short (x y w : E) : anchor (pt x) (pt y) w ≤ ‖x - y‖ := by
  apply (min_le_left _ _).trans
  apply max_le
  · rw [pt_zero,pt_zero]
    exact abs_norm_sub_norm_le _ _
  · simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x-w) (y-w)

theorem anchor_comm (P Q : Profile E) (w : E) : anchor P Q w = anchor Q P w := by
  unfold anchor pairDist
  rw [abs_sub_comm (P.F 0),abs_sub_comm (P.F w),add_comm]

theorem far_anchor (P Q : Profile E) (w : E) (h : 5 * (P.F 0 + Q.F 0) ≤ ‖w‖) :
    anchor P Q w = 0 := by
  refine le_antisymm ((min_le_right _ _).trans ?_) (anchor_pos _ _ _)
  have he (a : ℝ) (ha : 5*a ≤ ‖w‖) : max 0 (a - ‖w‖/5) = 0 := max_eq_left (by linarith)
  unfold radius
  rw [he _ (by linarith [Q.nonneg 0]),he _ (by linarith [P.nonneg 0]),add_zero]

theorem pair_tri (P Q R : Profile E) (w : E) :
    pairDist P R w ≤ pairDist P Q w + pairDist Q R w :=
  max_le ((abs_sub_le _ (Q.F 0) _).trans
    (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_sub_le _ (Q.F w) _).trans
    (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem radius_tri (P Q : Profile E) (w : E) :
    radius P w ≤ pairDist P Q w + radius Q w := by
  have ha : |P.F 0 - Q.F 0| ≤ pairDist P Q w := le_max_left _ _
  apply max_le (add_nonneg ((abs_nonneg _).trans ha) (radius_pos _ _))
  have hb : Q.F 0 - ‖w‖ / 5 ≤ radius Q w := le_max_right _ _
  linarith [le_abs_self (P.F 0 - Q.F 0)]

theorem anchor_tri (P Q R : Profile E) (w : E) :
    anchor P R w ≤ anchor P Q w + anchor Q R w := by
  have he : pairDist R Q w = pairDist Q R w := by
    unfold pairDist
    rw [abs_sub_comm (R.F 0),abs_sub_comm (R.F w)]
  have hr := radius_tri R Q w
  rw [he] at hr
  unfold anchor
  rcases le_total (pairDist P Q w) (radius P w + radius Q w) with h | h <;>
    rcases le_total (pairDist Q R w) (radius Q w + radius R w) with k | k
  · rw [min_eq_left h,min_eq_left k]
    exact (min_le_left _ _).trans (pair_tri _ _ _ _)
  · rw [min_eq_left h,min_eq_right k]
    apply (min_le_right _ _).trans
    linarith [radius_tri P Q w]
  · rw [min_eq_right h,min_eq_left k]
    apply (min_le_right _ _).trans
    linarith
  · rw [min_eq_right h,min_eq_right k]
    apply (min_le_right _ _).trans
    linarith [radius_pos Q w]

theorem anchor_lower (x y w : E) {r : ℝ} (h : ‖y-w‖ ≤ r)
    (ht : anchor (pt x) (pt y) w ≤ r) : ‖x-y‖/3 ≤ r := by
  rcases min_le_iff.mp ht with ha | ha
  · have hb : |‖x-w‖ - ‖y-w‖| ≤ r := (le_max_right _ _).trans ha
    have hc := norm_sub_le_norm_sub_add_norm_sub x w y
    rw [norm_sub_rev w y] at hc
    linarith [le_abs_self (‖x-w‖ - ‖y-w‖)]
  · unfold radius at ha
    rw [pt_zero,pt_zero] at ha
    have hb := norm_le_norm_sub_add w y
    rw [norm_sub_rev] at hb
    linarith [le_max_right 0 (‖x‖ - ‖w‖ / 5),le_max_right 0 (‖y‖ - ‖w‖ / 5),
      norm_nonneg x,norm_nonneg y,norm_sub_le x y]

theorem anchor_cont {P : J → Profile E} {Q : Profile E} (R : Profile E)
    (h : ∀ z, Tendsto (fun i ↦ (P i).F z) U (𝓝 (Q.F z)))
    {w : J → E} {u : E} (ht : Tendsto w U (𝓝 u)) :
    Tendsto (fun i ↦ anchor (P i) R (w i)) U (𝓝 (anchor Q R u)) := by
  have hv := varying h ht
  have hr := varying (P := fun _ ↦ R) (Q := R) (fun z ↦ tendsto_const_nhds) ht
  have hnorm := ht.norm.div_const 5
  exact (((h 0).sub_const (R.F 0)).abs.max (hv.sub hr).abs).min
    ((tendsto_const_nhds.max ((h 0).sub hnorm)).add
      (tendsto_const_nhds.max (hnorm.const_sub (R.F 0))))

end Kalton.Profile
