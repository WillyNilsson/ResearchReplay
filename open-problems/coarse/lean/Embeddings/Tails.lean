import Embeddings.Base

/-!
# Scalar block norms and tails of an ℓ¹ sum
-/
noncomputable section
open Filter Topology
namespace Coarse

variable {I : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]

def weights (x : lp E 1) : One I :=
  ⟨fun i => ‖x i‖, memℓp_gen (by
    simp only [ENNReal.toReal_one, Real.rpow_one, norm_norm]
    exact (sum_norm x).summable)⟩

@[simp] lemma weights_apply (x : lp E 1) (i : I) : weights x i = ‖x i‖ := rfl

@[simp] lemma weights_norm (x : lp E 1) : ‖weights x‖ = ‖x‖ := by
  rw [← (sum_norm (weights x)).tsum_eq]
  simp only [weights_apply, norm_norm]
  exact (sum_norm x).tsum_eq

def tail (F : Finset I) (x : lp E 1) : ℝ := ‖x‖ - ∑ i ∈ F, ‖x i‖

lemma weights_tail (F : Finset I) (x : lp E 1) : tail F (weights x) = tail F x := by
  simp only [tail, weights_apply, weights_norm, norm_norm]

lemma tail_le (F : Finset I) (x : lp E 1) : tail F x ≤ ‖x‖ :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)

lemma weights_dist (x y : lp E 1) : ‖weights x - weights y‖ ≤ ‖x - y‖ := by
  have u := sum_norm_sub (weights x) (weights y)
  have v := sum_norm_sub x y
  rw [← u.tsum_eq, ← v.tsum_eq]
  exact u.summable.tsum_le_tsum (fun i => by
    rw [weights_apply, weights_apply, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _) v.summable

lemma weights_uc : UniformContinuous (weights (E := E)) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun x y h => ?_⟩
  rw [dist_eq_norm] at h ⊢
  exact (weights_dist x y).trans_lt h

lemma tail_sub (F : Finset I) (x y : lp E 1) :
    tail F (x-y) ≤ tail F x + tail F y := by
  have h := ((sum_norm x).add (sum_norm y)).sub (sum_norm_sub x y)
  have he := h.summable.sum_le_tsum F
    (fun i _ => sub_nonneg.mpr (norm_sub_le (x i) (y i)))
  rw [h.tsum_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib] at he
  simp only [tail, lp.coeFn_sub, Pi.sub_apply]
  linarith

lemma tail_transfer (F : Finset I) (x y : lp E 1) :
    tail F y ≤ tail F x + ‖weights x - weights y‖ := by
  rw [← weights_tail F x, ← weights_tail F y]
  have h := tail_sub F (weights x) (weights x - weights y)
  rw [sub_sub_cancel] at h
  exact h.trans (add_le_add_right (tail_le _ _) _)

lemma finite_tail (x : lp E 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset I, tail F x < ε := by
  have hu : Tendsto (fun F : Finset I => ∑ i ∈ F, ‖x i‖) atTop (𝓝 ‖x‖) := sum_norm x
  obtain ⟨F, hF⟩ := (hu.eventually (lt_mem_nhds
    (show ‖x‖ - ε < ‖x‖ by linarith))).exists
  change ‖x‖ - ε < ∑ i ∈ F, ‖x i‖ at hF
  exact ⟨F, by unfold tail; linarith⟩

lemma coord_uc (i : I) : UniformContinuous (fun x : lp E 1 => x i) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun x y h => ?_⟩
  rw [dist_eq_norm] at h ⊢
  exact (coord_le (x - y) i).trans_lt h

end Coarse
