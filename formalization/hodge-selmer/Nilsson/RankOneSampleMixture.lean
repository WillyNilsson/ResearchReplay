module

public import Nilsson.RankOneSampleDraw

/-! Conditional asymptotic transfer with the best available error per cell. -/
@[expose] public section
noncomputable section
namespace Nilsson.Sampling
open Module LinearMap Filter Topology
open scoped Classical
variable {X : Type*}

attribute [local instance] Draw.samples Draw.gv Draw.ga Draw.gw Draw.mv Draw.ma Draw.mw
  Draw.fv Draw.fa Draw.fw

namespace Mixture
variable (M : Mixture X)

def combined (d : ℕ) := ∑ i, (M.cell i).combined d


def rankOneLoss (d : ℕ) := ∑ i, (M.cell i).rankOneLoss d

theorem combined_le_old (d : ℕ) : M.combined d ≤ M.loss d :=
  Finset.sum_le_sum fun _ _ => min_le_left _ _

theorem combined_le_rankOne (d : ℕ) : M.combined d ≤ M.rankOneLoss d :=
  Finset.sum_le_sum fun _ _ => min_le_right _ _

theorem combined_nonnegative (d : ℕ) : 0 ≤ M.combined d := by
  apply Finset.sum_nonneg
  intro i _
  have ht : 0 ≤ (M.cell i).total := Finset.sum_nonneg fun x _ => (M.cell i).pos x
  rw [Draw.combined]
  apply le_min
  · unfold Draw.loss
    split
    · exact le_min (Finset.sum_nonneg fun _ _ => le_max_right _ _) (Real.sqrt_nonneg _)
    · exact ht
  · unfold Draw.rankOneLoss
    split
    · exact le_max_right _ _
    · exact ht

theorem combined_bound (d : ℕ) : M.failure ≤ (1/2:ℝ)^d + M.combined d := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => (M.cell i).combined_estimate d
  rwa [Finset.sum_add_distrib,← Finset.mul_sum,M.normalized,mul_one] at hh

theorem combined_many (d : ℕ) (s : Set X)
    (transfer : ∀ i x, 0 < (M.cell i).weight x →
      ¬ (M.cell i).bad ((M.cell i).perturb x) → (M.cell i).label x ∈ s) :
    1 - ((1/2:ℝ)^d + M.combined d) ≤ M.inside s := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => (M.cell i).cover s (transfer i)
  rw [M.normalized,Finset.sum_add_distrib] at hh
  exact sub_le_iff_le_add'.mpr (hh.trans (add_le_add_left (M.combined_bound d) _))

theorem combined_failure_tends_to_zero (b : ℕ → Mixture X) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hl : Tendsto (fun n => (b n).combined (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => (b n).failure) atTop (𝓝 0) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).comp hd
  refine squeeze_zero (fun n => ?_) (fun n => (b n).combined_bound (d n)) (by simpa using hp.add hl)
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact ((b n).cell i).pos x

/-- Labels need not be determined by the output matrix. The mass
inside a finite set is computed on the samples, even if they collide. -/
theorem combined_infinitely_many (b : ℕ → Mixture X) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hl : Tendsto (fun n => (b n).combined (d n)) atTop (𝓝 0))
    (esc : ∀ s : Set X, s.Finite → Tendsto (fun n => (b n).inside s) atTop (𝓝 0))
    (P : X → Prop)
    (transfer : ∀ n i x, 0 < ((b n).cell i).weight x →
      ¬ ((b n).cell i).bad (((b n).cell i).perturb x) →
        P (((b n).cell i).label x)) : Set.Infinite {x | P x} := by
  intro hf
  let s := {x | P x}
  have ht := (combined_failure_tends_to_zero b d hd hl).add (esc s hf)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ)+0 < 1 by norm_num))).exists
  apply (not_le_of_gt hn)
  change 1 ≤ (b n).failure + (b n).inside s
  rw [← (b n).normalized,failure,inside,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => ((b n).cell i).cover s (transfer n i)

theorem rankOne_infinitely_many (b : ℕ → Mixture X) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hl : Tendsto (fun n => (b n).rankOneLoss (d n)) atTop (𝓝 0))
    (esc : ∀ s : Set X, s.Finite → Tendsto (fun n => (b n).inside s) atTop (𝓝 0))
    (P : X → Prop)
    (transfer : ∀ n i x, 0 < ((b n).cell i).weight x →
      ¬ ((b n).cell i).bad (((b n).cell i).perturb x) →
        P (((b n).cell i).label x)) : Set.Infinite {x | P x} :=
  combined_infinitely_many b d hd (squeeze_zero (fun n => (b n).combined_nonnegative _)
    (fun n => (b n).combined_le_rankOne _) hl) esc P transfer

end Mixture
end Nilsson.Sampling
end
