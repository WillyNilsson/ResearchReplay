import LpO.Normals
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Gaussian moments and Lp norms
We only need that the absolute p-th moment of a standard normal
is finite and positive. Its numerical value cancels.
-/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
namespace LpO

def moment (p : ℝ) := ∫ x, ‖x‖^p ∂normal

theorem moment_pos {p : ℝ≥0∞} (hp : 0 < p.toReal) : 0 < moment p.toReal := by
  obtain ⟨hp₀,hp₁⟩ := ENNReal.toReal_pos_iff.mp hp
  have hm : Integrable (fun x : ℝ ↦ ‖x‖ ^ p.toReal) normal :=
    (memLp_id_gaussianReal' p hp₁.ne).integrable_norm_rpow hp₀.ne' hp₁.ne
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  rw [moment,integral_pos_iff_support_of_nonneg (fun _ ↦ by dsimp; positivity) hm]
  have he : Function.support (fun x : ℝ ↦ ‖x‖ ^ p.toReal) = ({0}:Set ℝ)ᶜ := by
    ext x
    simp [Function.mem_support,hp.ne']
  rw [he,measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
  simp

theorem integral_combo (s : Finset ℕ) (u : ℕ → ℕ) (hu : Set.InjOn u (↑s)) (c : ℕ → ℝ)
    (p : ℝ) (hp : 0 ≤ p) :
    (∫ x, ‖∑ j ∈ s, c j * x (u j)‖^p ∂streams) =
      (∑ j ∈ s, (c j)^2)^(p/2) * moment p := by
  let L : Stream → ℝ := fun x ↦ ∑ j ∈ s, c j * x (u j)
  let r := ∑ j ∈ s, (c j)^2
  have hr : 0 ≤ r := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL : Measurable L := by unfold L; fun_prop
  have hm : Continuous (fun x : ℝ ↦ ‖x‖^p) := (Real.continuous_rpow_const hp).comp continuous_norm
  calc
    _ = ∫ y, ‖y‖^p ∂streams.map L := (integral_map hL.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ x, ‖Real.sqrt r * x‖^p ∂normal := by
      unfold L
      rw [sum_law s u hu c,integral_map (by fun_prop) hm.aestronglyMeasurable]
    _ = ∫ x, r^(p/2) * ‖x‖^p ∂normal := by
      apply integral_congr_ae
      filter_upwards with x
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul hr]
      ring_nf
    _ = _ := integral_const_mul _ _

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

theorem norm_moment (hp : 0 < p.toReal) (f : Lp ℝ p μ)
    (g : α → ℝ) (he : ⇑f =ᵐ[μ] g) :
    ‖f‖^p.toReal = ∫ x, ‖g x‖^p.toReal ∂μ := by
  obtain ⟨hp₀,hp₁⟩ := ENNReal.toReal_pos_iff.mp hp
  rw [Lp.norm_def,toReal_eLpNorm (Lp.memLp f).1,
    lpNorm_eq_integral_norm_rpow_toReal hp₀.ne' hp₁.ne (Lp.memLp f).1,
    Real.rpow_inv_rpow (integral_nonneg (fun _ ↦ by positivity)) hp.ne']
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem sum_coe {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ p μ) (g : ι → α → ℝ)
    (h : ∀ i, ⇑(f i) =ᵐ[μ] g i) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Lp.coeFn_zero ℝ p μ)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (Lp.coeFn_add _ _).trans ((h i).add ih)

end LpO
