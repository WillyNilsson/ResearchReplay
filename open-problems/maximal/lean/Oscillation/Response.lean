import Oscillation.Tensor
import Oscillation.Amplify

/-!
Product input and exact output under a dilated tensor density.
-/
namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure

abbrev Domain (V : Type*) (m k : ℕ) := Fin m → Fin k → Fin m → V
abbrev Angles (m k : ℕ) := Fin m → Fin k → ℝ
abbrev Seeds (m k : ℕ) := Fin m → Fin k → Fin 4

variable {m k : ℕ} {φ : ℝ → ℝ}

def input (d : Design φ m) (θ : Angles m k) (w : Seeds m k) : ℝ :=
  ∏ j, score (d.b j) (θ j) (w j)

lemma input_mean (d : Design φ m) (θ : Angles m k) : mean (input d θ) = 1 := by
  unfold input
  rw [mean_prod (fun j ↦ score (d.b j) (θ j))]
  simp [score_mean]

lemma input_nonneg (d : Design φ m) (θ : Angles m k) (w : Seeds m k) : 0 ≤ input d θ w :=
  Finset.prod_nonneg (fun j _ ↦ score_nonneg (d.bound j) _ _)

lemma input_bound (d : Design φ m) (θ : Angles m k) (w : Seeds m k) :
    input d θ w ≤ ((2 : ℝ)^k)^m := by
  calc
    _ ≤ ∏ _j : Fin m, ∏ _u : Fin k, (2:ℝ) := by
      apply Finset.prod_le_prod (fun j _ ↦ score_nonneg (d.bound j) _ _)
      intro j _
      exact Finset.prod_le_prod (fun _ _ ↦ (wave_bounds (d.bound j) _ _).1)
        (fun _ _ ↦ (wave_bounds (d.bound j) _ _).2)
    _ = _ := by simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def angles (v : V →L[ℝ] ℝ) (d : Design φ m) (x : Domain V m k) : Angles m k :=
  fun j u ↦ linearPhase v (d.ξ j) (x j u)

def field (v : V →L[ℝ] ℝ) (d : Design φ m) (w : Seeds m k) (x : Domain V m k) : ℝ :=
  input d (angles v d x) w

@[fun_prop] lemma wave_continuous (a : ℝ) (i : Fin 4) :
    Continuous (fun x ↦ wave a x i) := by unfold wave; fun_prop

@[fun_prop] lemma score_continuous (a : ℝ) (w : Fin k → Fin 4) :
    Continuous (fun x ↦ score a x w) := by
  unfold score wave
  fun_prop

@[fun_prop] lemma angles_continuous (v : V →L[ℝ] ℝ) (d : Design φ m) :
    Continuous (angles v d (k := k)) := by
  unfold angles
  fun_prop

@[fun_prop] lemma field_continuous (v : V →L[ℝ] ℝ) (d : Design φ m) (w : Seeds m k) :
    Continuous (field v d w) := by
  unfold field input score wave
  fun_prop

variable [MeasureSpace V] [BorelSpace V] [IsAddHaarMeasure (volume : Measure V)]
  [FiniteDimensional ℝ V] {g : V → ℝ} (v : V →L[ℝ] ℝ)

def stacked (m k : ℕ) (g : V → ℝ) : Domain V m k → ℝ :=
  tensor m (tensor k (tensor m g))

omit [NormedSpace ℝ V] [BorelSpace V] [IsAddHaarMeasure (volume : Measure V)] [FiniteDimensional ℝ V] in
lemma stack_nonneg (hg : Kernel g) (m k : ℕ) : ∀ y, 0 ≤ stacked m k g y :=
  tensor_nonneg (tensor_nonneg (tensor_nonneg hg.pos m) k) m

omit [BorelSpace V] in
lemma stack_integrable (hg : Kernel g) (m k : ℕ) : Integrable (stacked m k g) :=
  tensor_integrable (tensor_integrable (tensor_integrable hg.int m) k) m

omit [BorelSpace V] in
lemma stack_mass (hg : Kernel g) (m k : ℕ) : (∫ y, stacked m k g y) = 1 := by
  simp only [stacked, tensor_integral, hg.mass, one_pow]

lemma response_one (hg : Kernel g) (d : Design (projected g v) m)
    (w : Fin k → Fin 4) (x : Fin k → Fin m → V) (i j : Fin m) :
    (∫ y, tensor k (tensor m g) y *
      ∏ u, wave (d.b j) (linearPhase v (d.ξ j) (x u + d.t i • y u)) (w u)) =
      if j = i then score d.a (fun u ↦ linearPhase v (d.ξ j) (x u)) w else 1 := by
  rw [tensor_factor _ (fun u y ↦
    wave (d.b j) (linearPhase v (d.ξ j) (x u + d.t i • y)) (w u))]
  simp_rw [tensor_wave v hg, d.response i j]
  by_cases h : j = i
  · simp [h, score]
  · simp [h, wave]

theorem response (hg : Kernel g) (d : Design (projected g v) m)
    (w : Seeds m k) (x : Domain V m k) (i : Fin m) :
    (∫ y, stacked m k g y * field v d w (x + d.t i • y)) =
      score d.a (angles v d x i) (w i) := by
  simp only [stacked, field, input, angles, score, Pi.add_apply, Pi.smul_apply]
  rw [tensor_factor (tensor k (tensor m g)) (fun j y ↦
    ∏ u, wave (d.b j) (linearPhase v (d.ξ j) (x j u + d.t i • y u)) (w j u))]
  simp_rw [response_one v hg d _ _ i]
  simp [score]

end
end Oscillation

