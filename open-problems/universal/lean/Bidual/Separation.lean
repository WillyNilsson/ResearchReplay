import Bidual.Readings

/-!
# Exact lower bound without a rounding error
-/
noncomputable section
namespace Bidual.Exact

lemma fine {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ k r, t ≤ mesh k r ∧ mesh k r < t + ε := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/ε) (show (1:ℝ) < 2^4 by norm_num)
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hk
  let v := radius k ^ 4
  have hp : 0 < v := pow_pos (radius_pos k) _
  have hu : 1 < v * ε := (div_lt_iff₀ hε).mp hk
  let r := ⌈t*v⌉₊
  exact ⟨k,r,(le_div_iff₀ hp).mpr (Nat.le_ceil _),
    (div_lt_iff₀ hp).mpr ((Nat.ceil_lt_add_one (mul_nonneg ht hp.le)).trans
      (by linarith))⟩

lemma threshold (x y : X) (i : ℕ) (b : Bool) (hy : 0 ≤ signed b y i) :
    signed b x i - signed b y i ≤ 3 * ‖measurements (series x - series y)‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k,r,hr,he⟩ := fine hy hε
  obtain ⟨p,hp,hb,hx⟩ := high x i b (mesh_nn k r)
  have hlo : raw y 0 p (mesh k r) = 0 := low y (by rw [hp,hb]; exact hr)
  have hi := measure_le (series x - series y) (.one p k r)
  rw [observe,map_sub,view_exact,view_exact,hlo,sub_zero] at hi
  linarith

lemma opposed (x y : X) (i : ℕ) (hx : 0 ≤ x i) (hy : y i ≤ 0) :
    x i - y i ≤ 3 * ‖measurements (series x - series y)‖ := by
  obtain ⟨p,hp,hb,h⟩ := high x i true (mesh_nn 0 0)
  obtain ⟨q,hq,hb',h'⟩ := high y i false (mesh_nn 0 0)
  have hi := measure_le (series x - series y)
    (.two p q (hp.trans hq.symm) (by simp [hb,hb']) 0 0 0 0)
  have hl : raw y 0 p (mesh 0 0) = 0 := low y (by simpa [hp,hb,signed,mesh] using hy)
  have hl' : raw x 0 q (mesh 0 0) = 0 := low x (by simpa [hq,hb',signed,mesh] using hx)
  rw [observe,ContinuousLinearMap.sub_apply,map_sub,map_sub] at hi
  simp only [view_exact,hl,hl',sub_zero,zero_sub] at hi
  have hm : mesh 0 0 = 0 := by simp [mesh]
  change x i - mesh 0 0 ≤ _ at h
  change -y i - mesh 0 0 ≤ _ at h'
  linarith

lemma one_coord (x y : X) (i : ℕ) :
    x i - y i ≤ 3 * ‖measurements (series x - series y)‖ := by
  rcases le_total 0 (y i) with h|h
  · exact threshold x y i true h
  rcases le_total 0 (x i) with h'|h'
  · exact opposed x y i h' h
  · have hh := threshold y x i false (neg_nonneg.mpr h')
    rw [← neg_sub (series x),map_neg,norm_neg] at hh
    change -y i - -x i ≤ _ at hh
    linarith

lemma measure_lower (x y : X) :
    dist x y ≤ 3 * ‖measurements (series x - series y)‖ := by
  apply Bidual.dist_le (by positivity)
  intro i
  have hh := one_coord y x i
  rw [← neg_sub (series x),map_neg,norm_neg] at hh
  exact abs_sub_le_iff.mpr ⟨one_coord _ _ _,hh⟩

end Bidual.Exact

