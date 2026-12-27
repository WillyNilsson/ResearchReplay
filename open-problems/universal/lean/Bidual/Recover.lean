import Bidual.Blocks
import Bidual.Evaluation

/-!
# Recovering the bidual norm up to a constant
-/
noncomputable section
namespace Bidual

lemma approx_norm (f : Dual) {ε : ℝ} (hε : 0 < ε) : ∃ n, ‖f - approx n f‖ ≤ ε := by
  obtain ⟨n,hn⟩ := late_blocks f (ε / 257) (by linarith)
  refine ⟨n,ContinuousLinearMap.opNorm_le_bound _ hε.le ?_⟩
  let g := f - approx n f
  apply of_finite_dense (s := {z | ‖g z‖ ≤ ε * ‖z‖})
    (isClosed_le g.continuous.norm (continuous_const.mul continuous_norm))
  intro z hz
  obtain ⟨m,hm⟩ := (finite_desc hz).2.1
  let v := project n (vals z)
  have he : vals v = cut n (vals z) := project_vals (vals_valid z) _
  have hs : ∃ k, Ends (vals (z-v)) k := by
    refine ⟨max m n, ?_⟩
    intro p hp
    rw [vals_sub,he,Pi.sub_apply,hm p ((le_max_left _ _).trans_lt hp),
      cut_ends _ _ p ((le_max_right _ _).trans_lt hp),sub_zero]
  have hl : Starts (vals (z-v)) n := by rw [vals_sub,he]; exact cut_tail _ _
  have hb : ‖z-v‖ ≤ 257 * ‖z‖ := (norm_sub_le _ _).trans (by
    linarith [show ‖v‖ ≤ 256 * ‖z‖ from project_le z n])
  have hg : g z = f (z-v) := by
    unfold g
    rw [ContinuousLinearMap.sub_apply,approx_apply,map_sub]
  change ‖g z‖ ≤ ε * ‖z‖
  rw [hg,Real.norm_eq_abs]
  exact (hn _ hs hl).trans (by nlinarith [mul_le_mul_of_nonneg_left hb hε.le])

lemma recover {w : Second} {u : ℝ} (h : Bound (arr w) u) : ‖w‖ ≤ Real.sqrt (8*u) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
  by_contra! hlt
  have hw : 0 < ‖w‖ := by
    by_contra! hn
    have hu := (w.le_opNorm f).trans (mul_nonpos_of_nonpos_of_nonneg hn (norm_nonneg f))
    exact (not_lt.mpr (hu.trans (by positivity))) hlt
  let δ := ‖w f‖ - Real.sqrt (8*u) * ‖f‖
  have hd : 0 < δ := sub_pos.mpr hlt
  obtain ⟨n,hn⟩ := approx_norm f (show 0 < δ / (2 * ‖w‖) by positivity)
  have he := (w.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn hw.le)
  rw [map_sub,approx_second] at he
  have ha : ‖w f - f (project n (arr w))‖ ≤ δ / 2 := by
    exact he.trans (by field_simp; exact le_rfl)
  have hs := project_norm (arr_valid w) h n
  have hb : ‖project n (arr w)‖ ≤ Real.sqrt (8*u) :=
    Real.le_sqrt (norm_nonneg _) (by linarith [h.nonneg]) |>.mpr hs
  have hm := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg f))
  have hz := norm_le_norm_sub_add (w f) (f (project n (arr w)))
  unfold δ at ha
  linarith

lemma recover_sq {w : Second} {u : ℝ} (h : Bound (arr w) u) : ‖w‖ ^ 2 ≤ 8*u := by
  refine (pow_le_pow_left₀ (norm_nonneg w) (recover h) 2).trans ?_
  rw [Real.sq_sqrt (by linarith [h.nonneg] : 0 ≤ 8*u)]

end Bidual

