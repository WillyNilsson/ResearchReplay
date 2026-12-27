import Bidual.Resolution

/-!
# Size, continuity and variation of a mesh correction
-/
noncomputable section
namespace Bidual.Exact

def rate (d : ℝ) := max d (Real.sqrt d)
lemma rate_nn (d : ℝ) : 0 ≤ rate d := (Real.sqrt_nonneg d).trans (le_max_right _ _)
lemma le_rate (d : ℝ) : d ≤ rate d := le_max_left _ _
lemma rate_sq {d : ℝ} (hd : 0 ≤ d) : d ≤ rate d ^ 2 := by
  simpa only [Real.sq_sqrt hd] using
    pow_le_pow_left₀ (Real.sqrt_nonneg d) (show Real.sqrt d ≤ rate d from le_max_right _ _) 2

lemma part_lip (k : ℕ) (x y : X) (δ γ : ℝ) (p : Site) :
    |part k x δ p - part k y γ p| ≤ 2 * radius k * gap x y δ γ := by
  have hh : |prev x δ k p - prev y γ k p| ≤ gap x y δ γ := by
    unfold prev
    split
    · rw [sub_self,abs_zero]; exact gap_nonneg _ _ _ _
    · exact raw_lip _ _ _ _ _ _
  have hp := radius_pos k
  have hg := gap_nonneg x y δ γ
  unfold part
  split
  · rw [← mul_sub,abs_mul,abs_of_pos hp]
    have hu := abs_le.mp (raw_lip x y δ γ (aim p) (mesh k p.1.r))
    have ht := abs_le.mp hh
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hp.le
  · rw [sub_self,abs_zero]; positivity

lemma part_size {k : ℕ} (hk : k ≠ 0) (x : X) (δ : ℝ) (p : Site) :
    |part k x δ p| ≤ 8 / radius k ^ 3 := by
  have hp := radius_pos k
  unfold part prev
  split
  · rw [abs_mul,abs_of_pos hp]
    apply (mul_le_mul_of_nonneg_left
      (threshold_lip x δ (aim p) _ _) hp.le).trans
    apply (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mesh_gap _ _) (by norm_num : (0:ℝ) ≤ 2)) hp.le).trans
    field_simp
    linarith
  · rw [abs_zero]; positivity

lemma point_rate (k : ℕ) (x y : X) (δ γ : ℝ) (p : Site) :
    |part k x δ p - part k y γ p| ≤ 8 * rate (gap x y δ γ) / radius k := by
  have hp := radius_pos k
  have hg := gap_nonneg x y δ γ
  have hl := part_lip k x y δ γ p
  by_cases hk : k = 0
  · subst k
    simp only [radius,pow_zero,div_one] at hl ⊢
    linarith [le_rate (gap x y δ γ)]
  have hs : |part k x δ p - part k y γ p| ≤ 16 / radius k ^ 3 := by
    exact (abs_sub _ _).trans ((add_le_add (part_size hk x δ p) (part_size hk y γ p)).trans
      (by rw [← add_div]; norm_num))
  have hb := rate_nn (gap x y δ γ)
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [← sq_abs, sq]
  apply (mul_le_mul hl hs (abs_nonneg _) (by positivity)).trans
  field_simp
  nlinarith [rate_sq hg]

def stock (x : X) (M t : ℕ) := reserve x (index M) (time M t + delay (index M))

lemma stock_anti (x : X) (M : ℕ) : Antitone (stock x M) :=
  fun _ _ h => reserve_anti x _ (Nat.add_le_add_right (time_mono M h) _)

lemma stock_bound (x : X) (M t : ℕ) : 0 ≤ stock x M t ∧ stock x M t ≤ 8 :=
  ⟨reserve_nonneg _ _ _,reserve_le _ _ _⟩

lemma raw_drop (x : X) {δ : ℝ} (hd : 0 ≤ δ) {q : ℝ} (hq : 0 ≤ q) (e : Jump) :
    |raw x δ (aim (e.p,e.b)) q - raw x δ (aim (e.p,e.a)) q| ≤
      (stock x e.p.m e.a - stock x e.p.m e.b) * radius (index e.p.m) := by
  by_cases hw : 0 < window x (index e.p.m)
  · simp only [stock,reserve,if_pos hw,time_at,← sub_div,div_mul_cancel₀ _ (radius_pos _).ne']
    have hu := time_mono e.p.m e.ab.le
    have h1 := tau_antitone x hu
    have h2 := tau_antitone x (Nat.sub_le_sub_right hu 1)
    have h3 := add_le_add h2 h1
    apply abs_max_le (by rw [sub_self,abs_zero]; exact sub_nonneg.mpr h3)
    rw [sub_sub_sub_cancel_right]
    apply abs_min_le (by simp only [aim,sub_self,abs_zero]; exact sub_nonneg.mpr h3)
    apply abs_min_le
    · simp only [aim]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · simp only [aim]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have hh (t : ℕ) : raw x δ (aim (e.p,t)) q = 0 :=
      le_antisymm (not_lt.mp fun h => hw (visible hd hq h).2.2) (nonneg _ _ _ _)
    simp [hh,stock,reserve,hw]

lemma part_drop (k : ℕ) (x : X) {δ : ℝ} (hd : 0 ≤ δ) (e : Jump) (ha : e.a ≠ 0) :
    |e.diff (part k x δ)| ≤
      2 * (stock x e.p.m e.a - stock x e.p.m e.b) / radius k ^ 3 := by
  have hp := radius_pos k
  have hn := sub_nonneg.mpr (stock_anti x e.p.m e.ab.le)
  by_cases hu : onBand k e.p.m
  · have hh : |prev x δ k (e.p,e.b) - prev x δ k (e.p,e.a)| ≤
        (stock x e.p.m e.a - stock x e.p.m e.b) * radius (index e.p.m) := by
      simp only [prev]
      split
      · rw [sub_self,abs_zero]
        exact mul_nonneg hn (radius_pos _).le
      · exact raw_drop _ hd (mesh_nn _ _) _
    have ht := abs_le.mp hh
    have hi := abs_le.mp (raw_drop x hd (mesh_nn k e.p.r) e)
    simp only [Jump.diff,Jump.wt,if_neg ha,part,if_pos hu]
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (radius_pos _)),abs_mul,abs_of_pos hp]
    apply le_trans (b := (radius e.p.m)⁻¹ * (radius k *
      (2*((stock x e.p.m e.a - stock x e.p.m e.b)*radius (index e.p.m)))))
    · apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (radius_pos _)).le
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hp.le
    · have hM := radius_pos e.p.m
      have hh' : radius k ^ 4 * radius (index e.p.m) ≤ radius e.p.m := by
        linarith [band_radius hu,radius_pos (index e.p.m)]
      have hm := mul_le_mul_of_nonneg_left hh' hn
      field_simp
      linarith
  · simp only [Jump.diff,part,if_neg hu,sub_self,mul_zero,abs_zero]
    positivity

end Bidual.Exact

