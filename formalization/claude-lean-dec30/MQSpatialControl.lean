import MaureySignTests

/-!
# Spatial control of the masked feature test (module `MQSpatialControl`)

Formalized content (distortion manuscript, lines 1490–1523):

* `spatialTest_le_iff`: for `α > 0` and `c ≥ 0`, the actual `Maurey.spatialTest`
  is at most `c` iff every allowed restricted feature norm is at most `α * c`.
* `spatialTest_empty_le`: for the empty mask family the test is `≤ c`
  for every `c ≥ 0`.
* `spatialTest_le_of_spatial_estimate`: from `‖Π_A F_v‖ ≤ ρ + √(2 s)`,
  `ρ ≤ α η / 2` and `√(2 s) ≤ α η / 2` the test is at most `η`.
  Nonnegativity of `η` is derived from these hypotheses, not assumed.
* `spatial_component_second_le`: if the spatial term of a `Maurey.SignList`
  is this test and the spatial estimate holds on every sign vector, then the
  sign second moment of that component, computed with the actual
  `Maurey.FiniteLaw` of signs, is at most `η ^ 2`.

The spatial estimate itself (`profile:bound` in the manuscript) is a hypothesis,
because it is an external geometric input. The second moment bound is proved here.
-/

open scoped BigOperators

namespace MQSpatialControl

open Maurey

section General

variable {V H K : Type*} [AddCommGroup V] [Module ℝ V]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Seminorms take nonnegative values. -/
theorem seminorm_nonneg (p : Seminorm ℝ V) (x : V) : 0 ≤ p x := by
  have h1 := map_sub_le_add p x x
  rw [sub_self, map_zero] at h1
  linarith

/-- The seminorm `v ↦ ‖restrict mask (feature v)‖` for one mask. -/
noncomputable def maskSeminorm (feature : V →ₗ[ℝ] H) (restrict : K → H →ₗ[ℝ] H)
    (mask : K) : Seminorm ℝ V :=
  (normSeminorm ℝ H).comp ((restrict mask).comp feature)

theorem maskSeminorm_apply (feature : V →ₗ[ℝ] H) (restrict : K → H →ₗ[ℝ] H)
    (mask : K) (v : V) :
    maskSeminorm feature restrict mask v = ‖restrict mask (feature v)‖ := rfl

theorem spatialTest_apply (feature : V →ₗ[ℝ] H) (restrict : K → H →ₗ[ℝ] H)
    (allowed : Finset K) {α : ℝ} (hα : 0 < α) (v : V) :
    spatialTest feature restrict allowed α v =
      α⁻¹ * (allowed.sup (maskSeminorm feature restrict)) v := by
  change (↑(Real.toNNReal α⁻¹) : ℝ) * (allowed.sup (maskSeminorm feature restrict)) v = _
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hα.le)]

theorem inv_mul_le_iff_of_pos {α : ℝ} (hα : 0 < α) (X c : ℝ) :
    α⁻¹ * X ≤ c ↔ X ≤ α * c := by
  constructor
  · intro h
    have h2 := mul_le_mul_of_nonneg_left h hα.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at h2
  · intro h
    have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hα.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at h2

/-- Scope: equivalence between `spatialTest v ≤ c` and the bounds
`‖restrict mask (feature v)‖ ≤ α * c` over all allowed masks. Here `α > 0`, `c ≥ 0`,
and the finite mask family may be arbitrary, including the empty family. -/
theorem spatialTest_le_iff (feature : V →ₗ[ℝ] H) (restrict : K → H →ₗ[ℝ] H)
    (allowed : Finset K) {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (v : V) :
    spatialTest feature restrict allowed α v ≤ c ↔
      ∀ mask ∈ allowed, ‖restrict mask (feature v)‖ ≤ α * c := by
  rw [spatialTest_apply feature restrict allowed hα v, inv_mul_le_iff_of_pos hα]
  constructor
  · intro h m hm
    have h2 : maskSeminorm feature restrict m v ≤
        (allowed.sup (maskSeminorm feature restrict)) v :=
      Seminorm.le_finset_sup_apply hm
    exact h2.trans h
  · intro h
    exact Seminorm.finset_sup_apply_le (mul_nonneg hα.le hc) (fun m hm => h m hm)

/-- Scope: for the empty mask family the test is at most every `c ≥ 0`. -/
theorem spatialTest_empty_le (feature : V →ₗ[ℝ] H) (restrict : K → H →ₗ[ℝ] H)
    {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (v : V) :
    spatialTest feature restrict (∅ : Finset K) α v ≤ c :=
  (spatialTest_le_iff feature restrict ∅ hα hc v).mpr (fun m hm => by simp at hm)

/-- Scope: the pointwise bound `test ≤ η` follows from the spatial estimate
`‖Π_A F_v‖ ≤ ρ + √(2s)` together with `ρ ≤ αη/2` and `√(2s) ≤ αη/2`. -/
theorem spatialTest_le_of_spatial_estimate (feature : V →ₗ[ℝ] H)
    (restrict : K → H →ₗ[ℝ] H) (allowed : Finset K) {α η ρ s : ℝ} (hα : 0 < α)
    (hρ : ρ ≤ α * η / 2) (hs : Real.sqrt (2 * s) ≤ α * η / 2) (v : V)
    (hest : ∀ mask ∈ allowed, ‖restrict mask (feature v)‖ ≤ ρ + Real.sqrt (2 * s)) :
    spatialTest feature restrict allowed α v ≤ η := by
  have hη : 0 ≤ η := by
    by_contra hneg
    push_neg at hneg
    have h1 := mul_neg_of_pos_of_neg hα hneg
    have h2 := Real.sqrt_nonneg (2 * s)
    linarith
  rw [spatialTest_le_iff feature restrict allowed hα hη v]
  intro m hm
  have := hest m hm
  linarith

end General

section Signs

variable {Ω E H : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Scope: assume the spatial term `S.spatial h` of a `SignList` is the
`spatialTest` of its feature. Assume the spatial estimate holds on every sign
vector, with `ρ, √(2s) ≤ αη/2`. Then the sign second moment of that test
component, under the actual uniform `FiniteLaw` of signs, is at most `η ^ 2`. -/
theorem spatial_component_second_le {j : ℕ} (S : SignList Ω E H j) (A : ℝ)
    (h : Fin (j + 1)) {K : Type*} (restrict : K → H →ₗ[ℝ] H) (allowed : Finset K)
    {α η ρ s : ℝ} (hα : 0 < α) (hρ : ρ ≤ α * η / 2)
    (hs : Real.sqrt (2 * s) ≤ α * η / 2)
    (hspatial : S.spatial h = spatialTest S.feature restrict allowed α)
    (hest : ∀ t : Fin S.dimension → Bool, ∀ mask ∈ allowed,
      ‖restrict mask (S.feature (fairSign t))‖ ≤ ρ + Real.sqrt (2 * s)) :
    S.signs.mean (fun t => (S.components A (.inr (.inr h)) (fairSign t))^2) ≤ η^2 := by
  have hpt : ∀ t : Fin S.dimension → Bool,
      (S.components A (.inr (.inr h)) (fairSign t))^2 ≤ η^2 := by
    intro t
    change (S.spatial h (fairSign t))^2 ≤ η^2
    rw [hspatial]
    have hb := spatialTest_le_of_spatial_estimate S.feature restrict allowed hα hρ hs
      (fairSign t) (hest t)
    have h0 := seminorm_nonneg (spatialTest S.feature restrict allowed α) (fairSign t)
    nlinarith [mul_self_le_mul_self h0 hb]
  calc S.signs.mean (fun t => (S.components A (.inr (.inr h)) (fairSign t))^2)
      ≤ S.signs.mean (fun _ => η^2) := S.signs.mean_mono hpt
    _ = η^2 := S.signs.mean_const _

end Signs

#print axioms MQSpatialControl.spatialTest_le_iff
#print axioms MQSpatialControl.spatialTest_empty_le
#print axioms MQSpatialControl.spatialTest_le_of_spatial_estimate
#print axioms MQSpatialControl.spatial_component_second_le

end MQSpatialControl
