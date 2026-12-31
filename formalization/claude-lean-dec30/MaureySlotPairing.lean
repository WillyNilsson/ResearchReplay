import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace Maurey

/-- A finite probability law. Different sites may carry different laws because
the first list fixes different draws when taking the conditional averages. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ t, 0 ≤ weight t
  total : ∑ t, weight t = 1

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω)

noncomputable def mean (f : Ω → ℝ) : ℝ := ∑ t, law.weight t * f t

theorem mean_nonneg {f : Ω → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ law.mean f :=
  Finset.sum_nonneg fun t _ => mul_nonneg (law.nonneg t) (hf t)

theorem mean_const (c : ℝ) : law.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, law.total, one_mul]

end FiniteLaw

/-- Weighted arithmetic/reciprocal Cauchy--Schwarz on the occupied outcomes.
The weights do not need to sum to one on the occupied subset. -/
theorem sum_weight_sq_le_coeff_mul_reciprocal {Ω : Type*} (s : Finset Ω)
    (w a : Ω → ℝ) (hw : ∀ t ∈ s, 0 ≤ w t) (ha : ∀ t ∈ s, 0 < a t) :
    (∑ t ∈ s, w t)^2 ≤
      (∑ t ∈ s, w t * a t) * (∑ t ∈ s, w t / a t) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun t ht => mul_nonneg (hw t ht) (ha t ht).le)
    (fun t ht => div_nonneg (hw t ht) (ha t ht).le) ?_
  intro t ht
  have he : w t * a t * (w t / a t) = (w t)^2 := by
    field_simp [(ha t ht).ne']
  exact he.ge

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single conditional row at a fixed site of the first list. The
diagonal relation retains the input slot identity p/a, not its averaged
pairing. Both arrays are interpreted as zero at unoccupied outputs. -/
structure SlotRow (Ω E : Type*) [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  law : FiniteLaw Ω
  occupied : Ω → Bool
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  direction : E
  coefficient : Ω → ℝ
  coefficient_pos : ∀ t, occupied t = true → 0 < coefficient t
  functional : Ω → E →L[ℝ] ℝ
  evaluation : ∀ t, occupied t = true → functional t direction = mass / coefficient t

namespace SlotRow

variable (r : SlotRow Ω E)

/-- The occupied outcomes of this conditional row. -/
def events : Finset Ω := Finset.univ.filter (fun t => r.occupied t = true)

noncomputable def activation : ℝ := ∑ t ∈ r.events, r.law.weight t

noncomputable def coeffSum : ℝ := ∑ t ∈ r.events, r.law.weight t * r.coefficient t

noncomputable def reciprocalSum : ℝ := ∑ t ∈ r.events, r.law.weight t / r.coefficient t

/-- The expected primal array. The coefficient is averaged against the
original law, so it includes the occupation probability. -/
noncomputable def primal : E := r.coeffSum • r.direction

/-- The expected dual array with inactive outcomes zeroed. -/
noncomputable def dual : E →L[ℝ] ℝ := ∑ t ∈ r.events, r.law.weight t • r.functional t

theorem primal_eq_sum : r.primal =
    ∑ t ∈ r.events, r.law.weight t • (r.coefficient t • r.direction) := by
  unfold primal coeffSum
  rw [Finset.sum_smul]
  simp only [smul_smul]

theorem dual_direction : r.dual r.direction = r.mass * r.reciprocalSum := by
  unfold dual reciprocalSum
  rw [sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hocc := (Finset.mem_filter.mp ht).2
  rw [smul_apply, smul_eq_mul, r.evaluation t hocc]
  ring

/-- The activated conditional pairing bound. No average pairing estimate is
assumed. It is the product of the two separate averages, with activation
appearing twice. -/
theorem activation_sq_mul_mass_le_pairing :
    r.activation^2 * r.mass ≤ r.dual r.primal := by
  have hcs := sum_weight_sq_le_coeff_mul_reciprocal r.events r.law.weight r.coefficient
    (fun t _ => r.law.nonneg t)
    (fun t ht => r.coefficient_pos t (Finset.mem_filter.mp ht).2)
  change r.activation^2 ≤ r.coeffSum * r.reciprocalSum at hcs
  unfold primal
  rw [map_smul, smul_eq_mul, dual_direction]
  calc
    _ ≤ (r.coeffSum * r.reciprocalSum) * r.mass :=
      mul_le_mul_of_nonneg_right hcs r.mass_nonneg
    _ = _ := by ring

/-- The actual occupation probability is at least one half in the shifted
model. This corollary isolates precisely that geometric input. -/
theorem quarter_mass_le_pairing (hactive : (1 / 2 : ℝ) ≤ r.activation) :
    r.mass / 4 ≤ r.dual r.primal := by
  have hsq : (1 / 4 : ℝ) ≤ r.activation^2 := by
    nlinarith [sq_nonneg (r.activation - 1 / 2)]
  calc
    r.mass / 4 = (1 / 4 : ℝ) * r.mass := by ring
    _ ≤ r.activation^2 * r.mass := mul_le_mul_of_nonneg_right hsq r.mass_nonneg
    _ ≤ r.dual r.primal := r.activation_sq_mul_mass_le_pairing

end SlotRow

#print axioms sum_weight_sq_le_coeff_mul_reciprocal
#print axioms SlotRow.activation_sq_mul_mass_le_pairing
#print axioms SlotRow.quarter_mass_le_pairing

end Maurey
