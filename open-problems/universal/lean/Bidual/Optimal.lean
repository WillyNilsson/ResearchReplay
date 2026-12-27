import Bidual.Graph
import Bidual.Main
import Bidual.Sharp

/-!
# An exact, simultaneous uniform and coarse Lipschitz solution

The inverse is Lipschitz on the image. No restriction on distances or
coordinates is imposed in the two-sided bound. The obstruction applies
even to discontinuous maps with arbitrary additive error.
-/
noncomputable section
open TopologicalSpace
namespace Bidual

lemma Exact.mono : Monotone Exact.rate :=
  fun _ _ h => max_le_max h (Real.sqrt_le_sqrt h)

theorem Exact.uniform : IsUniformEmbedding Exact.image := by
  apply (Metric.uniformity_basis_dist.isUniformEmbedding_iff' Metric.uniformity_basis_dist).mpr
  refine ⟨?_,?_,?_⟩
  · intro x y he
    have hh := (Exact.bounds x y).1
    rw [he,dist_self,mul_zero] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  · intro ε hε
    obtain ⟨r,hr,h⟩ := Exact.small_rate hε
    refine ⟨r,hr,?_⟩
    intro x y hxy
    exact (Exact.bounds x y).2.trans_lt
      ((Exact.mono (show dist x y < r from hxy).le).trans_lt h)
  · intro ε hε
    refine ⟨ε / 3,by linarith,?_⟩
    intro x y hxy
    change dist (Exact.image x) (Exact.image y) < ε / 3 at hxy
    change dist x y < ε
    linarith [(Exact.bounds x y).1]

theorem Exact.coarse : Coarse Exact.image := by
  constructor
  · intro R hR
    exact ⟨Exact.rate R,hR.trans_le (Exact.le_rate _),
      fun x y h => (Exact.bounds x y).2.trans (Exact.mono h)⟩
  · intro M hM
    exact ⟨3*M,by linarith,fun x y h => by linarith [(Exact.bounds x y).1]⟩

theorem exact_problem27 :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      CompleteSpace Y ∧ SeparableSpace (StrongDual ℝ (StrongDual ℝ Y)) ∧
      ∃ f : ZeroAtInftyContinuousMap ℕ ℝ → Y, IsUniformEmbedding f ∧ Coarse f ∧
        ∀ x y, dist x y / 3 ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ max (dist x y) (Real.sqrt (dist x y)) := by
  refine ⟨Exact.Y,inferInstance,inferInstance,inferInstance,Exact.sep,Exact.image,
    Exact.uniform,Exact.coarse,fun x y => ⟨?_,(Exact.bounds x y).2⟩⟩
  linarith [(Exact.bounds x y).1]

/-- Sharpness over all real normed targets with separable bidual. -/
theorem optimality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace (StrongDual ℝ (StrongDual ℝ E))]
    (f : ZeroAtInftyContinuousMap ℕ ℝ → E) {a b C : ℝ} (hb : 0 ≤ b)
    (hl : ∀ x y, a * dist x y - C ≤ dist (f x) (f y))
    (hu : ∀ x y, dist (f x) (f y) ≤ b * dist x y + C) :
    3 * a ≤ b := Obstruction.coarse_sharp f hb hl hu

end Bidual

