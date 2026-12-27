import Bidual.Profiles
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Ultrafilter

/-!
# Compact dual balls and countably many colors
-/
noncomputable section
open Filter Topology TopologicalSpace Metric
namespace Bidual.Obstruction

lemma same_color (f : Signs → ℕ) : ∃ A B, A ≠ B ∧ f A = f B := by
  by_contra! h
  have hi : Function.Injective f := by
    intro a b hab
    by_contra hn
    exact h a b hn hab
  let g := Function.invFun f
  let a : Signs := fun n => !(g n n)
  have he : g (f a) = a := Function.leftInverse_invFun hi a
  have hv : a (f a) = !(g (f a) (f a)) := rfl
  rw [he] at hv
  cases h' : a (f a) <;> simp [h'] at hv

lemma close {Z : Type*} [MetricSpace Z] [SeparableSpace Z] [Nonempty Z]
    (z : Signs → Z) {ε : ℝ} (hε : 0 < ε) : ∃ A B i, A i ≠ B i ∧ dist (z A) (z B) < ε := by
  choose f hf using fun A =>
    Metric.denseRange_iff.mp (denseRange_denseSeq Z) (z A) (ε/2) (by linarith)
  obtain ⟨A,B,h,hf'⟩ := same_color f
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨A,B,i,hi,?_⟩
  have hv := hf A
  rw [hf'] at hv
  exact (dist_triangle_right _ _ _).trans_lt (by linarith [hf B])

def U : Ultrafilter ℕ := Ultrafilter.of atTop

lemma large (i : ℕ) : ∀ᶠ n in U, i ≤ n :=
  (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma compact_limit (s : ℕ → StrongDual ℝ E) {M : ℝ} (h : ∀ i, ‖s i‖ ≤ M) :
    ∃ w : StrongDual ℝ E, ‖w‖ ≤ M ∧ ∀ x, Tendsto (fun n => s n x) U (𝓝 (w x)) := by
  let z : ℕ → WeakDual ℝ E := fun i => StrongDual.toWeakDual (s i)
  have hz : ∀ i, WeakDual.toStrongDual (z i) ∈ closedBall (0 : StrongDual ℝ E) M := by
    intro i
    change s i ∈ closedBall (0 : StrongDual ℝ E) M
    simpa only [Metric.mem_closedBall, dist_zero_right] using h i
  obtain ⟨w, hw, ht⟩ :=
    (WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ E) M).ultrafilter_le_nhds
      (U.map z) (le_principal_iff.mpr (show _ ∈ Filter.map z (U : Filter ℕ) from
        Filter.mem_map.mpr (mem_of_superset univ_mem (fun i _ => hz i))))
  refine ⟨WeakDual.toStrongDual w,?_,fun x => ?_⟩
  · change WeakDual.toStrongDual w ∈ closedBall _ _ at hw
    simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  · have hh : Tendsto z U (𝓝 w) := ht
    exact ((WeakDual.eval_continuous (𝕜 := ℝ) x).tendsto w).comp hh

lemma to_second (s : ℕ → E) {M : ℝ} (h : ∀ i, ‖s i‖ ≤ M) :
    ∃ w : StrongDual ℝ (StrongDual ℝ E), ∀ g : StrongDual ℝ E,
      Tendsto (fun n => g (s n)) U (𝓝 (w g)) := by
  obtain ⟨w,_,hw⟩ := compact_limit (fun i => NormedSpace.inclusionInDoubleDual ℝ E (s i))
    (M := M) (fun i => (NormedSpace.double_dual_bound ℝ E _).trans (h i))
  exact ⟨w,hw⟩

lemma norming (x y : E) : ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ g x - g y = dist x y := by
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (x-y)
  exact ⟨g,hg,by rw [← map_sub,dist_eq_norm]; simpa using he⟩

lemma edge (x y : E) (g : StrongDual ℝ E) (hg : ‖g‖ ≤ 1) :
    g x - g y ≤ dist x y := by
  rw [← map_sub,dist_eq_norm]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,one_mul] using g.le_of_opNorm_le hg (x-y))

end Bidual.Obstruction

