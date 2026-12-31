module

public import Nilsson.RankOneSample
public import Nilsson.DefectLaw

/-! Rank-one sampling after removal of fixed equations.
The common kernel may be nonzero when maximal rank remains possible. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling
open Module LinearMap Filter Topology
open scoped Classical
open Binary (F)
variable {X : Type*}

attribute [local instance] Draw.samples Draw.gv Draw.ga Draw.gw Draw.mv Draw.ma Draw.mw
  Draw.fv Draw.fa Draw.fw

namespace Draw
variable (C : Draw X)

abbrev sourceQ := C.V ⧸ ker C.p
abbrev targetQ := C.W ⧸ forced C.p C.T

local instance sourceFT : Fintype C.sourceQ := by
  let : Finite C.sourceQ := Finite.of_surjective _ (ker C.p).mkQ_surjective
  exact Fintype.ofFinite _

local instance targetFT : Fintype C.targetQ := by
  let : Finite C.targetQ := Finite.of_surjective _ (forced C.p C.T).mkQ_surjective
  exact Fintype.ofFinite _

local instance targetDualFT : Fintype (Dual F C.targetQ) := by
  let := AllRanks.finite_maps F C.targetQ F
  exact Fintype.ofFinite _

def rankOneFlat := ∀ x : C.sourceQ, x ≠ 0 → ∀ l : Dual F C.targetQ, l ≠ 0 →
    ∑ a, C.weight a * Binary.sign (l (noise C.p C.T (C.perturb a) x)) = 0

def rankOneError :=
  Binary.rankOneSum (base C.p C.T) (fun a => noise C.p C.T (C.perturb a)) C.weight /
    2^max (finrank F C.sourceQ) (finrank F C.targetQ)

def accessible (d : ℕ) :=
  finrank F (Defect.common C.p C.T) ≤ finrank F C.V - finrank F C.W ∧
  d ≤ Nat.dist (finrank F C.sourceQ) (finrank F C.targetQ)

def rankOneLoss (d : ℕ) := if C.accessible d then max C.rankOneError 0 else C.total

def combined (d : ℕ) := min (C.loss d) (C.rankOneLoss d)

theorem accessible_of_regular (d : ℕ) (h : C.regular d) : C.accessible d := by
  have hc : Defect.common C.p C.T = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    exact (Submodule.mem_bot F).mpr
      (h.1 hx.1 (zero_mem _) ((mem_ker.mp hx.2).trans (map_zero _).symm))
  exact ⟨by rw [hc,finrank_bot]; omega, by
    exact h.2.trans_eq (gap_eq C.p C.T h.1)⟩

theorem by_rankOne (d : ℕ) (h : C.accessible d) :
    C.failed ≤ (1/2:ℝ)^d * C.total + C.rankOneError := by
  have he (a : C.Ω) : C.bad (C.perturb a) ↔
      finrank F (range (base C.p C.T + noise C.p C.T (C.perturb a))) <
        min (finrank F C.sourceQ) (finrank F C.targetQ) := by
    unfold bad
    rw [← (Defect.full_iff C.p C.T).mpr h.1,Defect.rank_formula,Defect.capacity_eq,
      Nat.add_lt_add_iff_right]
    rfl
  unfold failed
  simp_rw [he]
  exact Binary.rankOne_gap _ _ _ C.pos d h.2

theorem flat_bound (d : ℕ) (h : C.accessible d) (flat : C.rankOneFlat) :
    C.failed ≤ (1/2:ℝ)^d * C.total := by
  have hh := C.by_rankOne d h
  rwa [rankOneError,Binary.rankOneSum_zero _ _ _ flat,zero_div,add_zero] at hh

theorem rankOne_estimate (d : ℕ) :
    C.failed ≤ (1/2:ℝ)^d * C.total + C.rankOneLoss d := by
  unfold rankOneLoss
  split
  next h => exact (C.by_rankOne d h).trans (add_le_add_right (le_max_left _ _) _)
  have h : C.failed ≤ C.total :=
    Finset.sum_le_sum fun x _ => by split <;> first | exact le_rfl | exact C.pos x
  have ht : 0 ≤ C.total := Finset.sum_nonneg fun x _ => C.pos x
  exact h.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) ht))

theorem combined_estimate (d : ℕ) :
    C.failed ≤ (1/2:ℝ)^d * C.total + C.combined d := by
  rw [combined,add_min]
  exact le_min (C.estimate d) (C.rankOne_estimate d)

end Draw
end Nilsson.Sampling
end
