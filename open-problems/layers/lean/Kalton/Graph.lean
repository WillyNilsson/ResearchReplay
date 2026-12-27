import Kalton.Main
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# An equivalent Hilbert-space norm with the maximum order discrepancy

We realize the norm as the norm on the graph of a bounded linear operator
from a countable real Hilbert space to a space of bounded functions.
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace InnerProductSpace
open scoped ENNReal RealInnerProductSpace
namespace Kalton

theorem hilbert_reflexive (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] : ReflexiveSpace F := by
  intro w
  let J : F →L[ℝ] StrongDual ℝ F :=
    (toDual ℝ F).toContinuousLinearEquiv.toContinuousLinearMap
  let a := w.comp J
  refine ⟨(toDual ℝ F).symm a, ?_⟩
  ext f
  obtain ⟨y, rfl⟩ := (toDual ℝ F).surjective f
  rw [NormedSpace.dual_def, toDual_apply_apply, real_inner_comm, toDual_symm_apply]
  rfl

theorem retract_reflexive {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hr : ReflexiveSpace F) (i : F →L[ℝ] G)
    (p : G →L[ℝ] F) (h : ∀ z, i (p z) = z) : ReflexiveSpace G := by
  intro w
  let P : StrongDual ℝ F →L[ℝ] StrongDual ℝ G :=
    (ContinuousLinearMap.compL ℝ G F ℝ).flip p
  obtain ⟨x, hx⟩ := hr (w.comp P)
  refine ⟨i x, ?_⟩
  ext g
  have he : g (i x) = w ((g.comp i).comp p) := DFunLike.congr_fun hx (g.comp i)
  have he' : (g.comp i).comp p = g := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, h]
  rw [he'] at he
  exact he

namespace Sharp

abbrev Idx := Option (ℕ ⊕ ℕ)
abbrev H := ↥(lp (fun _ : Idx ↦ ℝ) 2)
abbrev W := ↥(lp (fun _ : ℕ × ℕ ↦ ℝ) ∞)

theorem sepH : SeparableSpace H := by
  let b : Idx → H := fun i ↦ lp.single 2 i 1
  let P := Submodule.span ℝ (range b)
  have hs : IsSeparable (P : Set H) := (countable_range b).isSeparable.span
  apply isSeparable_univ_iff.mp
  apply hs.closure.mono
  intro x _
  have hx := lp.hasSum_single (show (2 : ℝ≥0∞) ≠ ∞ by simp) x
  apply isClosed_closure.mem_of_tendsto hx
  refine Eventually.of_forall (fun s ↦ subset_closure ?_)
  apply P.sum_mem
  intro i _
  have hi : b i ∈ P := Submodule.subset_span (mem_range_self i)
  have he : (x i) • b i = lp.single (E := fun _ : Idx ↦ ℝ) 2 i (x i) := by
    unfold b
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [← he]
  exact P.smul_mem _ hi

def score (x : H) (p : ℕ × ℕ) : ℝ :=
  if p.1 < p.2 then 4 * x none - 8 * x (some (.inl p.1)) - 8 * x (some (.inr p.2))
  else 4 * x none

theorem score_bound (x : H) (p : ℕ × ℕ) : ‖score x p‖ ≤ 20 * ‖x‖ := by
  have he (k : Idx) : |x k| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp) x k
  obtain ⟨a, a'⟩ := abs_le.mp (he none)
  obtain ⟨b, b'⟩ := abs_le.mp (he (some (.inl p.1)))
  obtain ⟨c, c'⟩ := abs_le.mp (he (some (.inr p.2)))
  rw [Real.norm_eq_abs]
  unfold score
  split <;> apply abs_le.mpr <;> constructor <;> linarith

def T₀ : H →ₗ[ℝ] W where
  toFun x := ⟨score x, memℓp_infty ⟨20 * ‖x‖, by
    rintro _ ⟨p, rfl⟩
    exact score_bound x p⟩⟩
  map_add' x y := by
    apply lp.ext
    funext p
    change score (x + y) p = score x p + score y p
    simp only [score, lp.coeFn_add, Pi.add_apply]
    split <;> ring
  map_smul' c x := by
    apply lp.ext
    funext p
    change score (c • x) p = c * score x p
    simp only [score, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split <;> ring

def T : H →L[ℝ] W := T₀.mkContinuous 20 (fun x ↦
  lp.norm_le_of_forall_le (by positivity) (score_bound x))

def graph : H →L[ℝ] H × W := (ContinuousLinearMap.id ℝ H).prod T

abbrev Space := ↥(graph.range)

def embed : H →L[ℝ] Space := graph.rangeRestrict

def back : Space →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ H W).comp (graph.range.subtypeL)

theorem inverse (z : Space) : embed (back z) = z := by
  obtain ⟨⟨a,b⟩, h⟩ := z
  obtain ⟨x, hx⟩ := h
  apply Subtype.ext
  change graph a = (a,b)
  have eq : x = a := congrArg Prod.fst hx
  exact (congrArg graph eq.symm).trans hx

theorem complete : CompleteSpace Space := by
  have he : (graph.range : Set (H × W)) = {p | T p.1 = p.2} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · rintro h
      exact ⟨p.1, Prod.ext rfl h⟩
  have hc : IsClosed (graph.range : Set (H × W)) := by
    rw [he]
    exact isClosed_eq (T.continuous.comp continuous_fst) continuous_snd
  exact hc.completeSpace_coe

theorem sep : SeparableSpace Space := by
  haveI := sepH
  have h : Function.Surjective embed := fun z ↦ ⟨back z, inverse z⟩
  exact h.denseRange.separableSpace embed.continuous

theorem refl : ReflexiveSpace Space :=
  retract_reflexive (hilbert_reflexive H) embed back inverse

theorem graph_norm (x : H) : ‖embed x‖ = max ‖x‖ ‖T x‖ := rfl

end Sharp
end Kalton
