import Oscillation.Character
import Oscillation.Phases
import Oscillation.Zeros

namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter

variable {V : Type*}

def tensor (m : ℕ) (g : V → ℝ) (x : Fin m → V) : ℝ := ∏ i, g (x i)

lemma tensor_nonneg {g : V → ℝ} (hg : ∀ x, 0 ≤ g x) (m : ℕ) :
    ∀ x, 0 ≤ tensor m g x :=
  fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ hg _)

@[fun_prop] lemma tensor_continuous [TopologicalSpace V] {g : V → ℝ}
    (hg : Continuous g) (m : ℕ) : Continuous (tensor m g) := by
  unfold tensor
  fun_prop

variable [MeasureSpace V] [SigmaFinite (volume : Measure V)]

lemma tensor_integrable {g : V → ℝ} (hg : Integrable g) (m : ℕ) :
    Integrable (tensor m g) :=
  Integrable.fintype_prod (f := fun _ : Fin m ↦ g) (fun _ ↦ hg)

lemma tensor_integral (g : V → ℝ) (m : ℕ) :
    (∫ x, tensor m g x) = (∫ x, g x)^m := by
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_volume_eq_pow (ι := Fin m) g)

lemma tensor_factor (g : V → ℝ) {m : ℕ} (f : Fin m → V → ℝ) :
    (∫ y, tensor m g y * ∏ i, f i (y i)) = ∏ i, ∫ y, g y * f i y := by
  simp only [tensor, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i y ↦ g y * f i y)

end
end Oscillation

namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasureSpace V] [BorelSpace V] [IsAddHaarMeasure (volume : Measure V)] [FiniteDimensional ℝ V]

structure Kernel (g : V → ℝ) : Prop where
  pos : ∀ y, 0 ≤ g y
  even : ∀ y, g (-y) = g y
  int : Integrable g
  mass : (∫ y, g y) = 1

variable {g : V → ℝ} {m : ℕ} (v : V →L[ℝ] ℝ)

def linearPhase (ξ : Fin m → ℝ) (x : Fin m → V) : ℝ :=
  ∑ i, ξ i * v (x i)

omit [MeasureSpace V] [BorelSpace V] [IsAddHaarMeasure (volume : Measure V)]
  [FiniteDimensional ℝ V] in
@[fun_prop] lemma linearPhase_continuous (ξ : Fin m → ℝ) :
    Continuous (linearPhase v ξ) := by
  unfold linearPhase
  fun_prop

lemma tensor_cis (hg : Kernel g) (ξ : Fin m → ℝ) (x : Fin m → V) (t r : ℝ) :
    (∫ y, (tensor m g y : ℂ) * cis (linearPhase v ξ (x + t • y) + r)) =
      (↑(∏ i, projected g v (t * ξ i)) : ℂ) * cis (linearPhase v ξ x + r) := by
  have hh (y : Fin m → V) : linearPhase v ξ (x + t • y) + r =
      (∑ i, (t * ξ i) * v (y i)) + (linearPhase v ξ x + r) := by
    simp only [linearPhase, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
      smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, ← add_assoc, add_comm _ (∑ i, ξ i * (t * v (y i))), add_assoc]
    simp only [mul_assoc, mul_left_comm (ξ _) t]
  simp_rw [hh, cis_add _ (linearPhase v ξ x + r), ← mul_assoc, cis_sum,
    tensor, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [integral_mul_const, integral_fintype_prod_volume_eq_prod
    (fun i y ↦ (g y : ℂ) * cis (t * ξ i * v y))]
  simp only [projected_complex hg.int hg.even]

lemma tensor_wave (hg : Kernel g) (ξ : Fin m → ℝ) (x : Fin m → V)
    (t b : ℝ) (j : Fin 4) :
    (∫ y, tensor m g y * wave b (linearPhase v ξ (x + t • y)) j) =
      wave (b * ∏ i, projected g v (t * ξ i)) (linearPhase v ξ x) j := by
  let f (y : Fin m → V) := linearPhase v ξ (x + t • y) + shift j
  have hf : Continuous f := by unfold f; fun_prop
  have hi := tensor_integrable hg.int m
  have hcos : Integrable (fun y ↦ tensor m g y * Real.cos (f y)) := by
    exact hi.mul_bdd (Real.continuous_cos.comp hf).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
  have he (y : Fin m → V) : tensor m g y * wave b (linearPhase v ξ (x + t • y)) j =
      tensor m g y + b * (tensor m g y * Real.cos (f y)) := by
    unfold wave f
    ring
  simp_rw [he]
  rw [integral_add hi (hcos.const_mul _), integral_const_mul, tensor_integral, hg.mass,
    one_pow, cos_integral hi hf]
  unfold f
  rw [tensor_cis v hg]
  simp only [wave, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, cis_re,
    zero_mul, sub_zero, mul_assoc]

end
end Oscillation

