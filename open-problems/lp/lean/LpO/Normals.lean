import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite linear combinations of independent normals
The injectivity requirement is local to the support of the sum.
-/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
namespace LpO

abbrev Stream := ℕ → ℝ
abbrev normal : Measure ℝ := gaussianReal 0 1
abbrev streams : Measure Stream := Measure.infinitePi (fun _ : ℕ ↦ normal)

theorem eval_law (n : ℕ) : MeasurePreserving (Function.eval n) streams normal :=
  measurePreserving_eval_infinitePi _ n

theorem eval_indep : iIndepFun (fun n : ℕ ↦ fun x : Stream ↦ x n) streams := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  unfold streams
  congr 1
  funext i
  exact (eval_law i).map_eq.symm

def varianceOf (a : ℝ) : ℝ≥0 := ⟨a^2,sq_nonneg a⟩

theorem eval_scale (n : ℕ) (a : ℝ) :
    streams.map (fun x ↦ a * x n) = gaussianReal 0 (varianceOf a) := by
  rw [show (fun x : Stream ↦ a * x n) = (fun t : ℝ ↦ a*t) ∘ Function.eval n from rfl,
    ← Measure.map_map (by fun_prop) (eval_law n).measurable,
    (eval_law n).map_eq,gaussianReal_map_const_mul,mul_zero,mul_one]
  rfl

theorem indep_sum_law {ι : Type*} (s : Finset ι) (u : ι → ℕ) (hu : Function.Injective u)
    (c : ι → ℝ) :
    streams.map (∑ j ∈ s, fun x : Stream ↦ c j * x (u j)) =
      gaussianReal 0 (∑ j ∈ s, varianceOf (c j)) := by
  classical
  let f (i : ι) (x : Stream) := c i * x (u i)
  have hi : iIndepFun f streams :=
    (eval_indep.precomp hu).comp (γ := fun _ ↦ ℝ) (fun i t ↦ c i * t) (by fun_prop)
  change streams.map (∑ j ∈ s, f j) = _
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,gaussianReal_zero_var]
    change streams.map (fun _ ↦ (0:ℝ)) = _
    rw [Measure.map_const,measure_univ,one_smul]
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    have hi' := (hi.indepFun_finset_sum_of_notMem (by unfold f; fun_prop) h).symm
    rw [gaussianReal_add_gaussianReal_of_indepFun hi' (eval_scale (u i) (c i)) ih,add_zero]

theorem sum_law (s : Finset ℕ) (u : ℕ → ℕ) (hu : Set.InjOn u (↑s)) (c : ℕ → ℝ) :
    streams.map (fun x ↦ ∑ j ∈ s, c j * x (u j)) =
      normal.map (fun t ↦ Real.sqrt (∑ j ∈ s, (c j)^2) * t) := by
  have hh : Function.Injective (fun j : s ↦ u j) :=
    fun a b he ↦ Subtype.ext (hu a.prop b.prop he)
  have h := indep_sum_law s.attach _ hh (fun j ↦ c j)
  rw [Finset.sum_attach s (fun j ↦ (fun x : Stream ↦ c j * x (u j))),
    Finset.sum_attach s (fun j ↦ varianceOf (c j))] at h
  rw [show (fun x : Stream ↦ ∑ j ∈ s, c j * x (u j)) =
    ∑ j ∈ s, (fun x : Stream ↦ c j * x (u j)) by ext; simp, h,
    gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_sum]
  exact (Real.sq_sqrt (sum_nonneg fun j _ ↦ sq_nonneg (c j))).symm

end LpO
