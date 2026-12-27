import Oscillation.Weak
import Oscillation.Layer

/-!
Comparison with centered averages over sublevel sets. Radius is parameterized by
the p-th power of the usual radius. Strict inequality is used throughout.
-/
namespace Oscillation
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X]
  [IsAddHaarMeasure (volume : Measure X)] [FiniteDimensional ℝ X]

def ballTest (h : X → ℝ) (f : X → ℝ) (L : ℝ) (x : X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ volume {y | h y < r} ≠ ⊤ ∧
    L * volume.real {y | h y < r} < ∫ y in {y | h y < r}, f (x + y)

lemma scale_large {S : Set X} {t : ℝ} (ht : 0 < t) (f : X → ℝ) (x : X) (L : ℝ)
    (h : L * volume.real S < ∫ y in S, f (x + t • y)) :
    L * volume.real (t • S) < ∫ y in t • S, f (x + y) := by
  have he := Measure.setIntegral_comp_smul_of_pos volume (fun z : X ↦ f (x+z)) S ht
  simp only [smul_eq_mul] at he
  rw [he, ← div_eq_inv_mul, lt_div_iff₀ (by positivity)] at h
  rw [real_def, Measure.addHaar_smul_of_nonneg volume ht.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rw [real_def] at h
  convert h using 1
  ring

lemma radial_dominates {H h : X → ℝ} {a : ℝ} (ha : 0 < a)
    (hh : ∀ x, 0 ≤ h x)
    (hscale : ∀ t : ℝ, 0 < t → ∃ b : ℝ, 0 < b ∧ ∀ y, h (t • y) = b * h y)
    (hrel : ∀ y, H y = Real.exp (-(h y)) * a)
    (hH : Measurable H) (hi : Integrable H) (hmass : (∫ y, H y) = 1)
    {f : X → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    {L : ℝ} (hL : 0 < L) {x : X} (hx : convTest H f L x) :
    ballTest h f L x := by
  obtain ⟨t,ht,htest⟩ := hx
  obtain ⟨b,hb,hb'⟩ := hscale t ht
  have hpos (y : X) : 0 ≤ H y := by rw [hrel]; positivity
  obtain ⟨r, hr, hbig⟩ := layer_comparison (F := fun y : X ↦ f (x + t • y))
    hH hpos hi hmass (hf.comp (by fun_prop)) (fun _ ↦ hnn _) hL htest
  let u := -Real.log (r/a)
  let S := {y | r < H y}
  have hS (y : X) : y ∈ S ↔ h y < u := by
    change r < H y ↔ h y < -Real.log (r/a)
    rw [hrel, ← div_lt_iff₀ ha, ← Real.log_lt_iff_lt_exp (div_pos hr ha)]
    constructor <;> intro H <;> linarith
  have hu : 0 < u := by
    by_contra! h
    have hempty : S = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
      ((hS y).mp hy).not_ge (h.trans (hh y))
    change L * volume.real S < ∫ y in S, f (x + t • y) at hbig
    simp [hempty] at hbig
  have hchange : t • S = {z | h z < b*u} := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      change h (t • y) < b * u
      rw [hb']
      exact mul_lt_mul_of_pos_left ((hS y).mp hy) hb
    · intro hz
      refine ⟨t⁻¹ • z, (hS _).mpr ?_, smul_inv_smul₀ ht.ne' _⟩
      apply lt_of_mul_lt_mul_left _ hb.le
      rw [← hb', smul_inv_smul₀ ht.ne']
      exact hz
  have fin : volume S < ⊤ := hi.measure_gt_lt_top hr
  refine ⟨b*u, mul_pos hb hu, ?_, ?_⟩
  · rw [← hchange, Measure.addHaar_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin.ne
  · rw [← hchange]
    exact scale_large ht f x L hbig

lemma radial_failure {H h : X → ℝ} {a C : ℝ} (ha : 0 < a)
    (hh : ∀ x, 0 ≤ h x)
    (hscale : ∀ t : ℝ, 0 < t → ∃ b : ℝ, 0 < b ∧ ∀ y, h (t • y) = b * h y)
    (hrel : ∀ y, H y = Real.exp (-(h y)) * a)
    (hH : Measurable H) (hi : Integrable H) (hmass : (∫ y, H y) = 1)
    (hc : Failure C (convTest H)) : Failure C (ballTest h) := by
  obtain ⟨f,L,E,hf,hfi,hfn,B,hL,hE,hE',hbig,htest⟩ := hc
  exact ⟨f,L,E,hf,hfi,hfn,B,hL,hE,hE',hbig,fun x hx ↦
    radial_dominates ha hh hscale hrel hH hi hmass hf hfn hL (htest x hx)⟩

end
end Oscillation

