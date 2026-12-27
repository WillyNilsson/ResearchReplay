import Bidual.Series

/-!
# Recovering the actual threshold values from the series

All linear readings have bounded norm, uniformly in the resolution.
-/
noncomputable section
namespace Bidual.Exact

def slot (p : Aim) (k r : ℕ) : Site :=
  (⟨band k p.m,p.i,r,p.pos⟩,p.n + delay (band k p.m))

lemma slot_aim (p : Aim) (k r : ℕ) : aim (slot p k r) = p := by
  cases p
  simp [aim,slot,time_at]

def view (p : Aim) : ℕ → ℕ → Dual
  | 0,r => coord (slot p 0 r)
  | k+1,r => view p k (r / 16) + (radius (k+1))⁻¹ • coord (slot p (k+1) r)

lemma view_est (p : Aim) (z : H) (k r : ℕ) :
    |view p k r z| ≤ (2 - (radius k)⁻¹) * ‖z‖ := by
  induction k generalizing r with
  | zero =>
    rw [view,radius,pow_zero,inv_one,show (2:ℝ)-1 = 1 by norm_num,one_mul]
    exact read_le z (.point _)
  | succ k ih =>
    rw [view,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (inv_pos.mpr (radius_pos _))]
    have h1 : |coord (slot p (k+1) r) z| ≤ ‖z‖ := read_le z (.point _)
    apply (add_le_add (ih (r/16)) (mul_le_mul_of_nonneg_left h1
      (inv_pos.mpr (radius_pos _)).le)).trans
    exact le_of_eq (by unfold radius; rw [pow_succ]; field_simp; ring)

lemma view_bound (p : Aim) (z : H) (k r : ℕ) : |view p k r z| ≤ 2 * ‖z‖ :=
  (view_est p z k r).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (inv_pos.mpr (radius_pos _)).le) (norm_nonneg _))

lemma view_exact (p : Aim) (x : X) (k r : ℕ) :
    view p k r (series x) = raw x 0 p (mesh k r) := by
  have hh (k r : ℕ) : onBand k (slot p k r).1.m := (on_band _ _ _).mpr rfl
  induction k generalizing r with
  | zero =>
    rw [view,series_coord x _ (hh 0 r),part,if_pos (hh 0 r),slot_aim,prev,if_pos rfl,
      sub_zero,radius,pow_zero,one_mul]
    rfl
  | succ k ih =>
    rw [view,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      ih,series_coord x _ (hh (k+1) r),part,if_pos (hh (k+1) r),prev,
      if_neg (Nat.succ_ne_zero _),slot_aim,inv_mul_cancel_left₀ (radius_pos _).ne']
    change raw x 0 p (mesh k (r/16)) +
      (raw x 0 p (mesh (k+1) r) - raw x 0 p (mesh (k+1) (parent r))) = _
    rw [mesh_step]
    ring

inductive Gauge where
  | one (p : Aim) (k r : ℕ)
  | two (p q : Aim) (i : p.i = q.i) (b : p.pos ≠ q.pos) (k r l s : ℕ)

instance : TopologicalSpace Gauge := ⊥
instance : DiscreteTopology Gauge := ⟨rfl⟩

def observe : Gauge → Dual
  | .one p k r => view p k r
  | .two p q _ _ k r l s => view p k r - view q l s

lemma observe_bound (z : H) (a : Gauge) : |observe a z| ≤ 4 * ‖z‖ := by
  cases a with
  | one p k r => rw [observe]; linarith [view_bound p z k r,norm_nonneg z]
  | two p q i b k r l s =>
    rw [observe,ContinuousLinearMap.sub_apply]
    exact (abs_sub _ _).trans (by linarith [view_bound p z k r,view_bound q z l s])

lemma observe_lip (x y : X) (a : Gauge) :
    |observe a (series x - series y)| ≤ dist x y := by
  cases a with
  | one p k r =>
    rw [observe,map_sub,view_exact,view_exact]
    simpa only [gap,sub_self,abs_zero,add_zero] using raw_lip x y 0 0 p (mesh k r)
  | two p q hi hb k r l s =>
    rw [observe,ContinuousLinearMap.sub_apply,map_sub,map_sub]
    simp only [view_exact]
    exact raw_pair _ _ hi hb (mesh_nn _ _) (mesh_nn _ _)

abbrev Measurements := BoundedContinuousFunction Gauge ℝ

def display (z : H) : Measurements := BoundedContinuousFunction.mkOfBound
  ⟨fun a => observe a z,continuous_of_discreteTopology⟩ (8*‖z‖) (by
    intro i j
    change dist (observe i z) (observe j z) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [observe_bound z i,observe_bound z j]))

def measurements : H →L[ℝ] Measurements :=
  LinearMap.mkContinuous
    { toFun := display
      map_add' := by
        intro u v
        apply BoundedContinuousFunction.ext
        intro a
        exact map_add (observe a) u v
      map_smul' := by
        intro c z
        apply BoundedContinuousFunction.ext
        intro a
        exact map_smul (observe a) c z }
    4 (by
      intro z
      exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun a => by
        rw [Real.norm_eq_abs]
        exact observe_bound z a)

lemma measure_upper (x y : X) : ‖measurements (series x - series y)‖ ≤ dist x y := by
  apply (BoundedContinuousFunction.norm_le dist_nonneg).mpr
  intro a
  rw [Real.norm_eq_abs]
  exact observe_lip _ _ _

lemma measure_le (z : H) (a : Gauge) : observe a z ≤ ‖measurements z‖ :=
  (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact BoundedContinuousFunction.norm_coe_le_norm (measurements z) a)

end Bidual.Exact

