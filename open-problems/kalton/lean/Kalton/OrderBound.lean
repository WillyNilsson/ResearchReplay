import Kalton.Main

/-!
# An obstruction from a bounded distance matrix

Only the ordinary, sequential double limit property is needed here.
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace

namespace Kalton

/-- Stable distances cannot uniformly separate the two triangles of a
bounded infinite matrix. The subsequence selection is included explicitly. -/
theorem Stable.order_bound {A : Type*} {d : A → A → ℝ} (hd : Stable d) (X Y : ℕ → A)
    {a b L H : ℝ} (h : ∀ i j, d (X i) (Y j) ∈ Icc L H)
    (hu : ∀ i j, j ≤ i → d (X i) (Y j) ≤ a)
    (hl : ∀ i j, i < j → b ≤ d (X i) (Y j)) : b ≤ a := by
  let F : ℕ → ℕ → Icc L H := fun i j ↦ ⟨d (X i) (Y j), h i j⟩
  obtain ⟨u, σ, hs, hu'⟩ := CompactSpace.tendsto_subseq F
  obtain ⟨v, τ, ht, hv'⟩ := CompactSpace.tendsto_subseq (fun j i ↦ F i j)
  have hc (j) : Tendsto (fun i ↦ d (X (σ i)) (Y j)) atTop (𝓝 (u j).val) :=
    tendsto_subtype_rng.mp (tendsto_pi_nhds.mp hu' j)
  have he (i) : Tendsto (fun j ↦ d (X i) (Y (τ j))) atTop (𝓝 (v i).val) :=
    tendsto_subtype_rng.mp (tendsto_pi_nhds.mp hv' i)
  have hca (j) : (u j).val ≤ a := by
    apply le_of_tendsto (hc j)
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop j)] with i hi
    exact hu _ _ hi
  have heb (i) : b ≤ (v i).val := by
    apply ge_of_tendsto (he i)
    filter_upwards [ht.tendsto_atTop.eventually (eventually_gt_atTop i)] with j hj
    exact hl _ _ hj
  obtain ⟨p, α, ha, hp⟩ := CompactSpace.tendsto_subseq (u ∘ τ)
  obtain ⟨q, β, hb, hq⟩ := CompactSpace.tendsto_subseq (v ∘ σ)
  have hpe := tendsto_subtype_rng.mp hp
  have hqe := tendsto_subtype_rng.mp hq
  have hpq : p.val = q.val := by
    refine hd (X ∘ σ ∘ β) (Y ∘ τ ∘ α)
      (fun j ↦ (u (τ (α j))).val) (fun i ↦ (v (σ (β i))).val) p.val q.val ?_
    exact ⟨fun j ↦ (hc (τ (α j))).comp hb.tendsto_atTop, hpe,
      fun i ↦ (he (σ (β i))).comp ha.tendsto_atTop, hqe⟩
  have hp' : p.val ≤ a := le_of_tendsto hpe
    (Eventually.of_forall (fun i ↦ hca (τ (α i))))
  have hq' : b ≤ q.val := ge_of_tendsto hqe
    (Eventually.of_forall (fun j ↦ heb (σ (β j))))
  exact hq'.trans (hpq.ge.trans hp')

end Kalton
