module

public import Nilsson.RankOneSampleInert
import Mathlib.Tactic.Ring

/-! A sufficiency criterion using absolute bounds on individual character sums. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling
open Module LinearMap Finset Filter Topology
open scoped Classical
open Binary (F)

namespace Binary
variable {V W Ω : Type*}
  [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup W] [Module F W] [Fintype W] [Fintype (Dual F W)] [Fintype Ω]

theorem rankOneSum_le (b : V →ₗ[F] W) (f : Ω → (V →ₗ[F] W)) (w : Ω → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x : V, x ≠ 0 → ∀ l : Dual F W, l ≠ 0 →
      |∑ a, w a * sign (l (f a x))| ≤ ε) :
    rankOneSum b f w ≤ 2^finrank F V * (2^finrank F W * ε) := by
  calc
    _ ≤ ∑ _x ∈ univ.erase (0:V), ∑ _l ∈ univ.erase (0:Dual F W), ε := by
      refine sum_le_sum fun x hx => sum_le_sum fun l hl => ?_
      have hb := abs_le.mp (h x (mem_erase.mp hx).1 l (mem_erase.mp hl).1)
      by_cases hz : l (b x) = 0
      · rw [hz,sign_zero,one_mul]
        exact hb.2
      rw [show sign (l (b x)) = -1 from ite_eq_right hz,neg_one_mul]
      exact neg_le.mpr hb.1
    _ ≤ ∑ _x : V, ∑ _l : Dual F W, ε := by
      refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) ?_).trans ?_
      · exact fun _ _ _ => sum_nonneg fun _ _ => hε
      exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg
        (erase_subset _ _) (fun _ _ _ => hε)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,card_dual,card_real]

end Binary

attribute [local instance] Draw.samples Draw.gv Draw.ga Draw.gw Draw.mv Draw.ma Draw.mw
  Draw.fv Draw.fa Draw.fw Draw.sourceFT Draw.targetFT Draw.targetDualFT

variable {X : Type*}

namespace Draw
variable (C : Draw X)

def smallBias (ε : ℝ) :=
  ∀ x : C.sourceQ, x ≠ 0 → ∀ l : Dual F C.targetQ, l ≠ 0 →
    |∑ a, C.weight a * Binary.sign (l (noise C.p C.T (C.perturb a) x))| ≤ ε

def biasCost (ε : ℝ) := 2^min (finrank F C.sourceQ) (finrank F C.targetQ) * ε

theorem error_le (ε : ℝ) (hε : 0 ≤ ε) (h : C.smallBias ε) :
    C.rankOneError ≤ C.biasCost ε := by
  rw [rankOneError,div_le_iff₀ (by positivity)]
  refine (Binary.rankOneSum_le _ _ _ ε hε h).trans_eq ?_
  unfold biasCost
  rcases le_total (finrank F C.sourceQ) (finrank F C.targetQ) with hm|hm
  · rw [min_eq_left hm,max_eq_right hm]
    ring
  rw [min_eq_right hm,max_eq_left hm]
  ring

theorem smallBias_bound (d : ℕ) (hd : C.accessible d) (ε : ℝ) (hε : 0 ≤ ε)
    (h : C.smallBias ε) : C.failed ≤ (1/2:ℝ)^d * C.total + C.biasCost ε :=
  (C.by_rankOne d hd).trans (add_le_add_right (C.error_le ε hε h) _)

theorem loss_le (d : ℕ) (hd : C.accessible d) (ε : ℝ) (hε : 0 ≤ ε)
    (h : C.smallBias ε) : C.combined d ≤ C.biasCost ε := by
  refine (min_le_right _ _).trans ?_
  rw [rankOneLoss,ite_eq_left hd]
  exact max_le (C.error_le ε hε h) (by unfold biasCost; positivity)

end Draw

namespace Mixture

/-- Each cell has its own dimension and its own bound on individual
rank-one sums. The hypotheses do not test any higher rank. -/
theorem smallBias_infinitely_many (b : ℕ → Mixture X) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (ε : ∀ n, Fin (b n).n → ℝ)
    (h : ∀ n i, ((b n).cell i).accessible (d n) ∧ 0 ≤ ε n i ∧
      ((b n).cell i).smallBias (ε n i))
    (hl : Tendsto (fun n => ∑ i, ((b n).cell i).biasCost (ε n i)) atTop (𝓝 0))
    (esc : ∀ s : Set X, s.Finite → Tendsto (fun n => (b n).inside s) atTop (𝓝 0))
    (P : X → Prop)
    (transfer : ∀ n i x, 0 < ((b n).cell i).weight x →
      ¬ ((b n).cell i).bad (((b n).cell i).perturb x) →
        P (((b n).cell i).label x)) : Set.Infinite {x | P x} := by
  refine combined_infinitely_many b d hd ?_ esc P transfer
  refine squeeze_zero (fun n => (b n).combined_nonnegative _) (fun n => ?_) hl
  exact sum_le_sum fun i _ =>
    ((b n).cell i).loss_le _ (h n i).1 _ (h n i).2.1 (h n i).2.2

end Mixture
end Nilsson.Sampling
end
