import LpO.Split

/-!
# Removing one label of a colored array
Synchronized labels need only lower semicontinuity. Independent choices
pay for both losses in the distinguished color.
-/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace LpO

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {f g : ℕ → Seq p} {a b : ℕ → ℝ} {M C : ℝ}

theorem loss_nonneg (hf : ∀ i, ‖f i‖ ≤ M) : 0 ≤ loss f :=
  Real.rpow_nonneg (ge_of_tendsto (radius_lim hf (center f))
    (Eventually.of_forall fun _ ↦ dist_nonneg)) _

theorem shared (hp : 0 < p.toReal) (hf : ∀ i, ‖f i‖ ≤ M) (hg : ∀ i, ‖g i‖ ≤ M)
    (ha : Tendsto a U (𝓝 (ul a))) (hb : Tendsto b U (𝓝 (ul b)))
    (h : ∀ i, en (f i) (g i) + a i + b i ≤ C) :
    en (center f) (center g) + ul a + ul b ≤ C := by
  let z := center f
  let w := center g
  have hh (s : Finset ℕ) :
      ∑ j ∈ s, |z j - w j|^p.toReal ≤ C - ul b - ul a := by
    have hl : Tendsto (fun i ↦ ∑ j ∈ s, |f i j - g i j|^p.toReal) U
        (𝓝 (∑ j ∈ s, |z j - w j|^p.toReal)) := by
      apply tendsto_finset_sum
      intro j _
      exact (((center_spec hf).2 j).sub ((center_spec hg).2 j)).abs.rpow_const (Or.inr hp.le)
    apply le_of_tendsto_of_tendsto hl ((tendsto_const_nhds.sub hb).sub ha)
    refine Eventually.of_forall fun i ↦ ?_
    have he : ∑ j ∈ s, |f i j - g i j|^p.toReal ≤ en (f i) (g i) :=
      lp.sum_rpow_le_norm_rpow hp (f i - g i) s
    exact he.trans (le_sub_iff_add_le.mpr (le_sub_iff_add_le.mpr (h i)))
  exact le_sub_iff_add_le.mp (le_sub_iff_add_le.mp
    (le_of_tendsto (en_sum hp z w) (Eventually.of_forall hh)))

theorem independent (hp : 0 < p.toReal) (hf : ∀ i, ‖f i‖ ≤ M) (hg : ∀ i, ‖g i‖ ≤ M)
    (ha : Tendsto a U (𝓝 (ul a))) (hb : Tendsto b U (𝓝 (ul b)))
    (h : ∀ i j, en (f i) (g j) + a i + b j ≤ C) :
    en (center f) (center g) + (ul a + loss f) + (ul b + loss g) ≤ C := by
  have hi (i : ℕ) : en (center g) (f i) + loss g + a i + ul b ≤ C := by
    apply le_of_tendsto (((split hp hg (f i)).add_const (a i)).add hb)
    exact Eventually.of_forall fun j ↦ by
      simpa only [en_comm (g j) (f i)] using h i j
  have hr : en (center f) (center g) + loss f + loss g + ul a + ul b ≤ C := by
    apply le_of_tendsto ((((split hp hf (center g)).add_const (loss g)).add ha).add_const (ul b))
    exact Eventually.of_forall fun i ↦ by
      simpa only [en_comm (center g) (f i)] using hi i
  linarith

end LpO
