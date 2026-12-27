import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reflexivity, weak limits and the dual ball

We use surjectivity of the canonical map to the continuous bidual as the
definition of reflexivity. The two compactness arguments use Banach-Alaoglu.
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace

namespace Kalton

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every continuous element of the bidual is evaluation at a vector of E. -/
def ReflexiveSpace : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)

/-- The weak-star compact dual unit ball. -/
abbrev Ball := ↥(WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1)

instance compactBall : CompactSpace (Ball E) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ E) 1)

variable {E}

/-- The functional represented by a point of the dual ball. -/
def ev (f : Ball E) : StrongDual ℝ E := WeakDual.toStrongDual f.val

theorem ev_norm (f : Ball E) : ‖ev f‖ ≤ 1 := by
  have hh : ev f ∈ closedBall (0 : StrongDual ℝ E) 1 := f.property
  simpa only [Metric.mem_closedBall, dist_zero_right] using hh

theorem ev_le (f : Ball E) (x : E) : |ev f x| ≤ ‖x‖ := by
  simpa only [one_mul, Real.norm_eq_abs] using (ev f).le_of_opNorm_le (ev_norm f) x

theorem ev_sub_le (f : Ball E) (x y : E) : |ev f x - ev f y| ≤ ‖x - y‖ := by
  rw [← map_sub]; exact ev_le f _

theorem ev_diff_le (f g : Ball E) (x : E) :
    |ev f x - ev g x| ≤ ‖ev f - ev g‖ * ‖x‖ := by
  simpa only [ContinuousLinearMap.sub_apply, Real.norm_eq_abs] using (ev f - ev g).le_opNorm x

theorem continuous_ev (x : E) : Continuous fun f : Ball E ↦ ev f x :=
  (WeakDual.eval_continuous (𝕜 := ℝ) x).comp continuous_subtype_val

theorem norming (x : E) : ∃ f : Ball E, ev f x = ‖x‖ := by
  obtain ⟨f, hf, he⟩ := exists_dual_vector'' ℝ x
  have hm : f ∈ closedBall (0 : StrongDual ℝ E) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf
  exact ⟨⟨StrongDual.toWeakDual f, hm⟩, by simpa using he⟩

instance nonemptyBall : Nonempty (Ball E) :=
  ⟨(norming (0 : E)).choose⟩

theorem norming_sub (x y : E) : ∃ f : Ball E, ev f x - ev f y = ‖x - y‖ := by
  obtain ⟨f, hf⟩ := norming (x - y)
  exact ⟨f, by rw [← map_sub, hf]⟩

/-- Dual norm balls are weak-star closed on the compact ball. -/
theorem ev_closed (z : StrongDual ℝ E) (r : ℝ) :
    IsClosed {g : Ball E | dist (ev g) z ≤ r} :=
  (WeakDual.isClosed_closedBall z r).preimage continuous_subtype_val

/-- The subspace spanned by a countable norming family is norm dense in the
dual. The argument here uses reflexivity exactly at the separating functional. -/
theorem dual_separable [SeparableSpace E] (hr : ReflexiveSpace E) :
    SeparableSpace (StrongDual ℝ E) := by
  let a := denseSeq E
  choose b hb using fun n ↦ norming (a n)
  let S : Set (StrongDual ℝ E) := Set.range fun n ↦ ev (b n)
  let P := Submodule.span ℝ S
  have hs : IsSeparable (P : Set (StrongDual ℝ E)) :=
    (Set.countable_range (fun n ↦ ev (b n))).isSeparable.span
  apply isSeparable_univ_iff.mp
  apply hs.closure.mono
  intro l _
  by_contra hl
  obtain ⟨w, u, hw, hu⟩ :=
    geometric_hahn_banach_closed_point P.convex.closure isClosed_closure hl
  obtain ⟨x, rfl⟩ := hr w
  have hu0 : 0 < u := by
    simpa using hw 0 (subset_closure P.zero_mem)
  have hx : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro hx
    subst x
    simp at hu
    linarith
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) x (‖x‖ / 4) (by linarith)
  change dist x (a i) < _ at hi
  rw [dist_eq_norm] at hi
  have hpos : 0 < ev (b i) x := by
    have h₁ := (abs_le.mp (ev_sub_le (b i) x (a i))).1
    have h₂ : ‖x‖ ≤ ‖x - a i‖ + ‖a i‖ := norm_le_norm_sub_add _ _
    linarith [hb i]
  have hiP : ev (b i) ∈ P := Submodule.subset_span (show ev (b i) ∈ S from ⟨i, rfl⟩)
  have h := hw _ (subset_closure (P.smul_mem (u / ev (b i) x) hiP))
  rw [map_smul, smul_eq_mul, NormedSpace.dual_def, div_mul_cancel₀ _ hpos.ne'] at h
  exact (lt_irrefl _ h)

variable {ι : Type*}

/-- Boundedness in the original norm. -/
def NormBounded (s : ι → E) : Prop := ∃ M : ℝ, 0 < M ∧ ∀ i, ‖s i‖ ≤ M

/-- Weak convergence along an ultrafilter, tested on the unit ball. -/
def WeakLim (U : Ultrafilter ι) (s : ι → E) (x : E) : Prop :=
  ∀ f : Ball E, Tendsto (fun i ↦ ev f (s i)) U (𝓝 (ev f x))

theorem compact_limit {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (U : Ultrafilter ι) (f : ι → K) : ∃ k, Tendsto f U (𝓝 k) := by
  obtain ⟨k, _, hk⟩ := isCompact_univ.ultrafilter_le_nhds (U.map f) (by simp)
  exact ⟨k, hk⟩


theorem dual_lim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ι → StrongDual ℝ F) (M : ℝ) (hM : ∀ i, ‖s i‖ ≤ M)
    (U : Ultrafilter ι) :
    ∃ w : StrongDual ℝ F, ∀ f : F, Tendsto (fun i ↦ s i f) U (𝓝 (w f)) := by
  let z : ι → WeakDual ℝ F := fun i ↦ StrongDual.toWeakDual (s i)
  have hz : ∀ i, WeakDual.toStrongDual (z i) ∈ closedBall (0 : StrongDual ℝ F) M := by
    intro i
    change s i ∈ closedBall (0 : StrongDual ℝ F) M
    simpa only [Metric.mem_closedBall, dist_zero_right] using hM i
  obtain ⟨w, _, hw⟩ :=
    (WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ F) M).ultrafilter_le_nhds
      (U.map z) (le_principal_iff.mpr (show _ ∈ Filter.map z (U : Filter ι) from
        Filter.mem_map.mpr (mem_of_superset univ_mem (fun i _ ↦ hz i))))
  refine ⟨WeakDual.toStrongDual w, fun f ↦ ?_⟩
  have ht : Tendsto z U (𝓝 w) := hw
  exact ((WeakDual.eval_continuous (𝕜 := ℝ) f).tendsto w).comp ht

theorem exists_weakLim (hr : ReflexiveSpace E) {s : ι → E} (hs : NormBounded s)
    (U : Ultrafilter ι) : ∃ x, WeakLim U s x := by
  obtain ⟨M, _, hM⟩ := hs
  obtain ⟨w, hw⟩ := dual_lim (fun i ↦ NormedSpace.inclusionInDoubleDual ℝ E (s i))
    M (fun i ↦ (NormedSpace.double_dual_bound ℝ E (s i)).trans (hM i)) U
  obtain ⟨x, rfl⟩ := hr w
  exact ⟨x, fun f ↦ hw (ev f)⟩

end Kalton
