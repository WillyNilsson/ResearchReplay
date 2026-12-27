import Kalton.Arbitrary
import Kalton.Sharp

/-!
# Kalton's two embedding questions

The map works on the whole normed space. Both bounded-distance and
divergent-distance control are included, as is uniform embeddability in
mathlib's sense. On the unit ball this follows by composition.
-/
noncomputable section
namespace Kalton

universe u v

/-- Bounded distances have bounded images, and uniformly over pairs,
divergent distances have divergent images. -/
def Coarse {A : Type u} {B : Type v} [MetricSpace A] [MetricSpace B] (f : A → B) : Prop :=
  (∀ R > (0:ℝ), ∃ M > (0:ℝ), ∀ x y, dist x y ≤ R → dist (f x) (f y) ≤ M) ∧
  (∀ M > (0:ℝ), ∃ R > (0:ℝ), ∀ x y, R ≤ dist x y → M ≤ dist (f x) (f y))

lemma from_estimates {A : Type u} {B : Type v} [MetricSpace A] [MetricSpace B] (f : A → B)
    (h : ∀ x y, dist x y / 3 ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ dist x y) :
    Coarse f ∧ IsUniformEmbedding f := by
  constructor
  · exact ⟨fun R hR => ⟨R,hR,fun x y hxy => (h x y).2.trans hxy⟩,
      fun M hM => ⟨3*M,by linarith,fun x y hxy => by linarith [(h x y).1]⟩⟩
  apply (Metric.uniformity_basis_dist.isUniformEmbedding_iff' Metric.uniformity_basis_dist).mpr
  refine ⟨?_,?_,?_⟩
  · intro x y he
    have hh := (h x y).1
    rw [he,dist_self] at hh
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  · intro ε hε
    exact ⟨ε,hε,fun x y hxy => (h x y).2.trans_lt hxy⟩
  · intro ε hε
    refine ⟨ε / 3,by linarith,?_⟩
    intro x y hxy
    change dist (f x) (f y) < ε / 3 at hxy
    change dist x y < ε
    linarith [(h x y).1]

/-- Every reflexive real Banach space, of any density, admits a single
coarse and uniform embedding into a stable metric space. -/
theorem problem_6_1 (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    ∃ (M : Type u) (_ : MetricSpace M), Stable (@dist M _) ∧ StableU (@dist M _) ∧
      ∃ f : E → M, Coarse f ∧ IsUniformEmbedding f ∧
        ∀ x y, dist x y / 3 ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ dist x y := by
  let source : MetricSpace E := inferInstance
  obtain ⟨m, hs, hu, hb⟩ := stable_metrization_all E hr
  have hd (x y : E) : dist x y / 3 ≤ distance m x y ∧ distance m x y ≤ dist x y := by
    simpa only [dist_eq_norm] using hb x y
  have hc := @from_estimates E E source m id hd
  exact ⟨E,m,hs,hu,id,hc.1,hc.2,hd⟩

/-- In particular, Kalton's uniform question on the unit ball. -/
theorem problem_6_2 (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    ∃ (M : Type u) (_ : MetricSpace M), Stable (@dist M _) ∧
      ∃ f : (Metric.closedBall (0:E) 1) → M, IsUniformEmbedding f := by
  obtain ⟨M, m, hs, _, f, _, _, hb⟩ := problem_6_1 E hr
  exact ⟨M,m,hs,(fun x => f x.val),
    (from_estimates _ (fun x y => hb x.val y.val)).2⟩

/-- A fixed real separable reflexive example still forces the constant
three if upper and lower bounds have additive errors. -/
theorem coarse_sharp {A : Type*} {d : A → A → ℝ} (hd : Stable d) (f : Sharp.Space → A)
    {a b C : ℝ} (h : ∀ x y, a * ‖x - y‖ - C ≤ d (f x) (f y) ∧
      d (f x) (f y) ≤ b * ‖x - y‖ + C) : 3 * a ≤ b := by
  by_contra! h'
  obtain ⟨r, hr⟩ := exists_nat_gt (2*C / (3*a-b))
  have hk := (div_lt_iff₀ (by linarith : 0 < 3*a-b)).mp hr
  have ht := Sharp.controls hd f (fun t => a*t-C) (fun t => b*t+C) h (r := r) (by positivity)
  linarith

end Kalton

