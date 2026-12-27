import Bidual.Charge

/-!
# Realization by a norm convergent series
-/
noncomputable section
namespace Bidual.Exact

variable {δ γ : ℝ}

lemma part_read (k : ℕ) (x y : X) (hd : 0 ≤ δ) (hg : 0 ≤ γ) (a : Test) :
    |read (part k x δ - part k y γ) a| ≤ 128 * rate (gap x y δ γ) / radius k := by
  have hh := read_bound (part_energy k x y hd hg) ((part_valid _ x hd).sub (part_valid _ y hg)) a
  have hp := rate_nn (gap x y δ γ)
  have hk := radius_pos k
  rw [Real.sqrt_sq (by positivity)] at hh
  exact hh.trans (by ring_nf; exact le_rfl)

def piece (k : ℕ) (x : X) (δ : ℝ) (hd : 0 ≤ δ) : Ambient :=
  BoundedContinuousFunction.mkOfBound ⟨read (part k x δ),continuous_of_discreteTopology⟩
    (2 * (128 * rate (gap x 0 δ δ) / radius k)) (by
      have hh (a : Test) := part_read k x 0 hd hd a
      simp only [part_zero k hd,sub_zero] at hh
      intro i j
      change dist (read (part k x δ) i) (read (part k x δ) j) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hh i,hh j]))

lemma small_rate {ε : ℝ} (hε : 0 < ε) : ∃ t > (0:ℝ), rate t < ε := by
  let t := min (ε / 2) ((ε/2)^2)
  have he : t ≤ (ε/2)^2 := min_le_right _ _
  have hs : Real.sqrt t ≤ ε/2 := Real.sqrt_le_iff.mpr ⟨by linarith,he⟩
  exact ⟨t,by unfold t; positivity, max_lt
    (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by linarith)⟩

lemma piece_mem (k : ℕ) (x : X) : piece k x 0 le_rfl ∈ finiteFields.topologicalClosure := by
  apply (Metric.mem_closure_iff (s := (finiteFields : Set Ambient))
    (a := piece k x 0 le_rfl)).mpr
  intro ε hε
  obtain ⟨t,ht,hte⟩ := small_rate (show 0 < ε / 128 by linarith)
  obtain ⟨n,hn⟩ := part_ends k x ht
  have hk := radius_pos k
  have hp := rate_nn t
  have hu : 128 * rate t / radius k < ε := by
    apply (div_lt_iff₀ hk).mpr
    nlinarith [one_radius k]
  refine ⟨piece k x t ht.le,⟨part k x t,n,part_valid _ _ ht.le,hn,fun _ => rfl⟩,
    lt_of_le_of_lt ?_ hu⟩
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro a
  change dist (read (part k x 0) a) (read (part k x t) a) ≤ _
  rw [Real.dist_eq,← read_sub]
  have hh := part_read k x x (le_refl 0) ht.le a
  simpa only [gap,dist_self,zero_sub,abs_neg,abs_of_pos ht,zero_add] using hh

def layer (x : X) (k : ℕ) : H := ⟨_,piece_mem k x⟩

lemma layer_vals (x : X) (k : ℕ) : vals (layer x k) = part k x 0 := rfl

lemma layer_diff (x y : X) (k : ℕ) :
    ‖layer x k - layer y k‖ ≤ 128 * rate (dist x y) * (1/2)^k := by
  have hn := rate_nn (dist x y)
  apply norm_le (by positivity)
  intro a
  rw [vals_sub,layer_vals,layer_vals]
  simpa only [gap,sub_self,abs_zero,add_zero,radius,one_mul,inv_pow,div_eq_mul_inv]
    using part_read k x y le_rfl le_rfl a

lemma layer_zero (k : ℕ) : layer 0 k = 0 := by
  apply vals_inj
  rw [layer_vals,part_zero _ le_rfl,vals_zero]

lemma geom (t : ℝ) : HasSum (fun k : ℕ => t * (1/2)^k) (t * 2) := by
  simpa only [show ((1:ℝ) - 1/2)⁻¹ = 2 by norm_num] using (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left t

lemma sum_layer (x : X) : Summable (layer x) := by
  apply Summable.of_norm_bounded (geom (128 * rate (dist x 0))).summable
  intro k
  simpa only [layer_zero,sub_zero] using layer_diff x 0 k

def series (x : X) : H := ∑' k, layer x k

lemma series_bound (x y : X) : ‖series x - series y‖ ≤ 256 * rate (dist x y) := by
  have hg := geom (128 * rate (dist x y))
  have hs : Summable (fun k => ‖layer x k - layer y k‖) := by
    apply Summable.of_norm_bounded hg.summable
    intro k
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact layer_diff _ _ _
  unfold series
  rw [← (sum_layer x).tsum_sub (sum_layer y)]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (layer_diff x y) hg.summable).trans ?_)
  rw [hg.tsum_eq]
  linarith

lemma series_coord (x : X) (p : Site) {k : ℕ} (h : onBand k p.1.m) :
    coord p (series x) = part k x 0 p := by
  unfold series
  rw [(coord p).map_tsum (sum_layer x),tsum_eq_single k]
  · rfl
  · intro j hj
    have hu : ¬ onBand j p.1.m := by unfold onBand at *; omega
    change part j x 0 p = 0
    exact if_neg hu

end Bidual.Exact

