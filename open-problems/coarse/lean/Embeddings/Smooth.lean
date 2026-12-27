import Embeddings.Base
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Continuous coarse sections of quotient maps

Suppose f approximates a section to within one, with a large-scale upper
bound. First use a convex selection on overlapping balls to get continuity.
A uniformly convergent series of corrections then gives an exact section.
-/
noncomputable section
open Set Filter Topology
namespace Coarse

variable {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma smooth (T : Z →L[ℝ] A) (f : A → Z)
    (hf : ∀ x, dist (T (f x)) x < 1)
    (hb : ∀ x y, dist (f x) (f y) ≤ 5 * dist x y + 16) :
    ∃ q : A → Z, Continuous q ∧ (∀ x, dist (T (q x)) x ≤ 1) ∧
      ∀ x y, dist (q x) (q y) ≤ 5 * dist x y + 58 := by
  let S (x : A) := (T ⁻¹' Metric.closedBall x 1) ∩ Metric.closedBall (f x) 21
  have hc : ∀ x, Convex ℝ (S x) := by
    intro x
    exact ((convex_closedBall x 1).linear_preimage T.toLinearMap).inter
      (convex_closedBall _ _)
  have he : ∀ x, ∃ z, ∀ᶠ y in 𝓝 x, z ∈ S y := by
    intro x
    refine ⟨f x, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x
      (show 0 < 1 - dist (T (f x)) x by linarith [hf x])] with y hy
    rw [Metric.mem_ball] at hy
    constructor
    · change dist (T (f x)) y ≤ 1
      linarith [dist_triangle (T (f x)) x y, dist_comm x y]
    · change dist (f x) (f y) ≤ 21
      linarith [hb x y, dist_comm x y, dist_nonneg (x := T (f x)) (y := x)]
  obtain ⟨q,hq⟩ := exists_continuous_forall_mem_convex_of_local_const hc he
  refine ⟨q, q.continuous, (fun x => (hq x).1), fun x y => ?_⟩
  have ha (z : A) : dist (q z) (f z) ≤ 21 := (hq z).2
  linarith [dist_triangle (q x) (f x) (q y), dist_triangle (f x) (f y) (q y),
    ha x, ha y, dist_comm (f y) (q y), hb x y]

def residual (T : Z →L[ℝ] A) (q : A → Z) : ℕ → A → A
| 0, x => (2 : ℝ) • (x - T (q x))
| n+1, x => (2 : ℝ) • (residual T q n x - T (q (residual T q n x)))

variable {T : Z →L[ℝ] A} {q : A → Z}

lemma residual_le (h : ∀ x, dist (T (q x)) x ≤ 1) (n : ℕ) (x : A) :
    ‖residual T q n x‖ ≤ 2 := by
  have hb (z : A) : ‖(2 : ℝ) • (z - T (q z))‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm]
    linarith [h z]
  cases n
  · exact hb x
  · exact hb _

lemma residual_cont (hq : Continuous q) (T : Z →L[ℝ] A) (n : ℕ) :
    Continuous (residual T q n) := by
  induction n with
  | zero => exact continuous_const.smul (continuous_id.sub (T.continuous.comp hq))
  | succ n ih =>
    exact continuous_const.smul (ih.sub (T.continuous.comp (hq.comp ih)))

def weight (n : ℕ) : ℝ := ((1:ℝ)/2)^(n+1)

lemma weight_sum : HasSum weight 1 := by
  have hs := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2)
    (by norm_num) (by norm_num)).mul_right ((1:ℝ)/2)
  norm_num at hs
  unfold weight
  simpa only [pow_succ, one_div] using hs

def term (T : Z →L[ℝ] A) (q : A → Z) (n : ℕ) (x : A) : Z :=
  weight n • q (residual T q n x)

lemma term_le (h : ∀ x, dist (T (q x)) x ≤ 1)
    (hb : ∀ x y, dist (q x) (q y) ≤ 5 * dist x y + 58) (n : ℕ) (x : A) :
    ‖term T q n x‖ ≤ weight n * (68 + ‖q 0‖) := by
  have hw : 0 ≤ weight n := by unfold weight; positivity
  rw [term, norm_smul, Real.norm_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  have hd := hb (residual T q n x) 0
  rw [dist_zero_right, dist_eq_norm] at hd
  linarith [residual_le h n x, norm_le_norm_sub_add (q (residual T q n x)) (q 0)]

end Coarse
