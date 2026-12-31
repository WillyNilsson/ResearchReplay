module

public import Nilsson.RankMomentError
public import Nilsson.RankMomentCubic
import Mathlib.Tactic.Linarith

/-! No growing dimension gap is needed once rank-three character
sums are controlled. Sample labels retain multiplicities. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling
open Module LinearMap Finset Filter Topology
open scoped Classical
open Binary (F)

namespace Binary
variable {V W Ω : Type*}
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup W] [Module F W] [Finite W] [Fintype Ω]

theorem rank_three (b : V →ₗ[F] W) (f : Ω → (V →ₗ[F] W)) (w : Ω → ℝ)
    (pos : ∀ a, 0 ≤ w a) (ε : ℝ) (hε : 0 ≤ ε) (h : LowRank f w 3 ε) :
    let m := min (finrank F V) (finrank F W)
    6 * (∑ a, w a) ≤ 21 * mass w (fun a => finrank F (range (b + f a)) = m) +
      29 * (ε * 2^(3*m)) := by
  let m := min (finrank F V) (finrank F W)
  have he (a : Ω) : deficit (b + f a) = 0 ↔ finrank F (range (b + f a)) = m := by
    have hr : finrank F (range (b + f a)) ≤ m :=
      le_min (b + f a).finrank_range_le (range (b + f a)).finrank_le
    change m - _ = 0 ↔ _
    omega
  have hc := Sieve.three_moments (fun a => deficit (b + f a)) w pos
    (show min (finrank F V) (finrank F W) ≤ max (finrank F V) (finrank F W) from min_le_max) ε hε
    (fun _ hj => moment_error b f w 3 ε hε h hj)
  simp_rw [he] at hc
  exact hc

end Binary

attribute [local instance] Draw.samples Draw.gv Draw.ga Draw.gw Draw.mv Draw.ma Draw.mw
  Draw.fv Draw.fa Draw.fw Draw.sourceFT Draw.targetFT Draw.targetDualFT

variable {X : Type*}

namespace Draw
variable (C : Draw X)

def optimal := mass C.weight (fun a =>
  finrank F (range (C.T + (C.perturb a).comp C.p)) = Defect.capacity C.p C.T)

def tripleCost (ε : ℝ) := ε * 2^(3*min (finrank F C.sourceQ) (finrank F C.targetQ))

theorem optimal_bound (ε : ℝ) (hε : 0 ≤ ε) (h : C.lowRank 3 ε) :
    6 * C.total ≤ 21 * C.optimal + 29 * C.tripleCost ε := by
  have he (a : C.Ω) :
      finrank F (range (C.T + (C.perturb a).comp C.p)) = Defect.capacity C.p C.T ↔
      finrank F (range (induced C.p C.T (C.perturb a))) =
        min (finrank F C.sourceQ) (finrank F C.targetQ) := by
    rw [Defect.rank_formula,Defect.capacity_eq,Nat.add_right_cancel_iff]
  unfold optimal
  simp_rw [he]
  exact Binary.rank_three (base C.p C.T) _ _ C.pos ε hε h

theorem two_sevenths (h : C.lowRank 3 0) : 2/7 * C.total ≤ C.optimal := by
  have hb := C.optimal_bound 0 le_rfl h
  rw [tripleCost,zero_mul] at hb
  linarith

theorem optimal_add_failed (hr : C.accessible 0) : C.optimal + C.failed = C.total := by
  unfold optimal failed bad total mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hu := Defect.rank_le C.p C.T (C.perturb a)
  rw [(Defect.full_iff C.p C.T).mpr hr.1] at hu ⊢
  split <;> split <;> first | omega | simp

def tripleLoss (ε : ℝ) :=
  if C.accessible 0 ∧ 0 ≤ ε ∧ C.lowRank 3 ε then C.tripleCost ε else C.total

theorem triple_estimate (ε : ℝ) :
    21 * C.failed ≤ 15 * C.total + 29 * C.tripleLoss ε := by
  unfold tripleLoss
  split
  next h => linarith [C.optimal_add_failed h.1,C.optimal_bound ε h.2.1 h.2.2]
  have h : C.failed ≤ C.total :=
    sum_le_sum fun x _ => by split <;> first | exact le_rfl | exact C.pos x
  have ht : 0 ≤ C.total := sum_nonneg fun x _ => C.pos x
  linarith

end Draw

namespace Mixture
variable (M : Mixture X)

def tripleLoss (ε : Fin M.n → ℝ) := ∑ i, (M.cell i).tripleLoss (ε i)

theorem triple_bound (ε : Fin M.n → ℝ) :
    21 * M.failure ≤ 15 + 29 * M.tripleLoss ε := by
  have hh := sum_le_sum (s := univ) fun i _ => (M.cell i).triple_estimate (ε i)
  rwa [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,M.normalized,mul_one] at hh

theorem triple_many (ε : Fin M.n → ℝ) (s : Set X)
    (transfer : ∀ i x, 0 < (M.cell i).weight x →
      ¬ (M.cell i).bad ((M.cell i).perturb x) → (M.cell i).label x ∈ s) :
    6 ≤ 21 * M.inside s + 29 * M.tripleLoss ε := by
  have hh := sum_le_sum (s := univ) fun i _ => (M.cell i).cover s (transfer i)
  rw [M.normalized,sum_add_distrib] at hh
  change 1 ≤ M.failure + M.inside s at hh
  linarith [M.triple_bound ε]

/-- An asymptotic upper bound strictly below 6/29 suffices for loss.
No dimension growth is assumed. -/
theorem triple_infinitely_many (b : ℕ → Mixture X)
    (ε : ∀ n, Fin (b n).n → ℝ) (δ : ℝ) (hδ : 29*δ < 6)
    (hl : ∀ᶠ n in atTop, (b n).tripleLoss (ε n) ≤ δ)
    (esc : ∀ s : Set X, s.Finite → Tendsto (fun n => (b n).inside s) atTop (𝓝 0))
    (P : X → Prop)
    (transfer : ∀ n i x, 0 < ((b n).cell i).weight x →
      ¬ ((b n).cell i).bad (((b n).cell i).perturb x) →
        P (((b n).cell i).label x)) : Set.Infinite {x | P x} := by
  intro hf
  let s := {x | P x}
  have hh := (esc s hf).eventually (gt_mem_nhds (show (0:ℝ) < (6-29*δ)/21 by linarith))
  obtain ⟨n,hn,hu⟩ := (hl.and hh).exists
  change (b n).inside s < _ at hu
  linarith [(b n).triple_many (ε n) s (transfer n)]

end Mixture
end Nilsson.Sampling
end
