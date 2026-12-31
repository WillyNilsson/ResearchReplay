import MaureyShifts
import MaureyCovariance

open scoped BigOperators NNReal

namespace Maurey

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω)

theorem mean_mono {f g : Ω → ℝ} (h : ∀ t, f t ≤ g t) : law.mean f ≤ law.mean g :=
  Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (law.nonneg t)

/-- The selected first list belongs to the support of the outer law. -/
theorem exists_pos_weight_lt_of_mean_lt (f : Ω → ℝ) {r : ℝ} (h : law.mean f < r) :
    ∃ t, 0 < law.weight t ∧ f t < r := by
  by_contra! hnone
  have hle : law.mean (fun _ => r) ≤ law.mean f := by
    apply Finset.sum_le_sum
    intro t _
    rcases (law.nonneg t).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hnone t hp) hp.le
  rw [law.mean_const] at hle
  exact (not_lt_of_ge hle) h

/-- Interchange the finite test sum and the expectation over signs. -/
theorem mean_sum {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) :
    law.mean (fun t => ∑ i, f i t) = ∑ i, law.mean (f i) := by
  simp_rw [mean, Finset.mul_sum]
  exact Finset.sum_comm

end FiniteLaw

section Max

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- The maximum is itself a seminorm. With no components it is zero. -/
noncomputable def maxTest [Fintype ι] (component : ι → Seminorm ℝ V) : Seminorm ℝ V :=
  Finset.univ.sup component

theorem component_le_maxTest [Fintype ι] (component : ι → Seminorm ℝ V) (i : ι) (v : V) :
    component i v ≤ maxTest component v :=
  Seminorm.le_finset_sup_apply (Finset.mem_univ i)

theorem maxTest_le_iff [Fintype ι] (component : ι → Seminorm ℝ V) (v : V)
    {r : ℝ} (hr : 0 ≤ r) : maxTest component v ≤ r ↔ ∀ i, component i v ≤ r := by
  constructor
  · intro h i
    exact (component_le_maxTest component i v).trans h
  · intro h
    exact Seminorm.finset_sup_apply_le hr (fun i _ => h i)

theorem maxTest_sq_le_sum_sq [Fintype ι] (component : ι → Seminorm ℝ V) (v : V) :
    (maxTest component v)^2 ≤ ∑ i, (component i v)^2 := by
  classical
  rcases Seminorm.zero_or_exists_apply_eq_finset_sup component Finset.univ v with
    h | ⟨i, hi, h⟩
  · rw [maxTest, h]
    simpa using (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (component i v))
  · rw [maxTest, h]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (component k v)) hi

/-- For a finite family of spatial restrictions, take the normalized maximal
norm of the restricted feature over the allowed masks. -/
noncomputable def spatialTest {H K : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (feature : V →ₗ[ℝ] H) (restrict : K → H →ₗ[ℝ] H)
    (allowed : Finset K) (alpha : ℝ) : Seminorm ℝ V :=
  Real.toNNReal alpha⁻¹ • allowed.sup
    (fun mask => (normSeminorm ℝ H).comp ((restrict mask).comp feature))

end Max

section Signs

variable {Ω E H : Type*} [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- One first list at label `j`. The two families of tests run over all
`h ≤ j`. The shift assumptions concern the conditional rows of Section 5. -/
structure SignList (Ω E H : Type*) [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (j : ℕ) where
  dimension : ℕ
  rows : Fin dimension → SlotRow Ω E
  groupSize : Fin dimension → ℕ
  site : Fin dimension → ℤ
  offset : Fin dimension → Ω → ℤ
  site_bounds : ∀ i, 1 ≤ site i ∧ site i ≤ (groupSize i : ℤ)
  uniform_offset : ∀ i, UniformOffsetMarginal (rows i).law (groupSize i) (offset i)
  occupied_iff : ∀ i t, (rows i).occupied t = true ↔
    1 ≤ site i + offset i t ∧ site i + offset i t ≤ (groupSize i : ℤ)
  total_mass : ∑ i, (rows i).mass = 1
  feature : (Fin dimension → ℝ) →ₗ[ℝ] H
  comparison : Fin (j + 1) → Seminorm ℝ (Fin dimension → ℝ)
  spatial : Fin (j + 1) → Seminorm ℝ (Fin dimension → ℝ)

namespace SignList

abbrev TestIndex (j : ℕ) := Fin 3 ⊕ (Fin (j + 1) ⊕ Fin (j + 1))

variable {j : ℕ} (S : SignList Ω E H j)

noncomputable def primal : (Fin S.dimension → ℝ) →ₗ[ℝ] E :=
  linearCombination (fun i => (S.rows i).primal)

noncomputable def dual : (Fin S.dimension → ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) :=
  linearCombination (fun i => (S.rows i).dual)

private noncomputable def scaledNorm {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ) (L : V →ₗ[ℝ] F) :
    Seminorm ℝ V :=
  Real.toNNReal A⁻¹ • (normSeminorm ℝ F).comp L

private theorem scaledNorm_apply {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {A : ℝ} (hA : 0 < A) (L : V →ₗ[ℝ] F) (v : V) :
    scaledNorm A L v = ‖L v‖ / A := by
  change (↑(Real.toNNReal A⁻¹) : ℝ) * ‖L v‖ = ‖L v‖ / A
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hA.le), div_eq_mul_inv, mul_comm]

/-- Include the three scaled norms and one comparison and spatial
seminorm for each earlier label and the current label. -/
noncomputable def components (A : ℝ) : TestIndex j → Seminorm ℝ (Fin S.dimension → ℝ)
  | .inl k => Fin.cases (scaledNorm A S.primal)
      (Fin.cases (scaledNorm (F := E →L[ℝ] ℝ) A S.dual) (fun _ => scaledNorm A S.feature)) k
  | .inr (.inl h) => S.comparison h
  | .inr (.inr h) => S.spatial h

noncomputable def test (A : ℝ) : Seminorm ℝ (Fin S.dimension → ℝ) :=
  maxTest (S.components A)

theorem primal_le (A : ℝ) (hA : 0 < A) (v : Fin S.dimension → ℝ) :
    ‖S.primal v‖ ≤ A * S.test A v := by
  rw [mul_comm, ← div_le_iff₀ hA, ← scaledNorm_apply hA S.primal v]
  exact component_le_maxTest (S.components A) (.inl 0) v

theorem dual_le (A : ℝ) (hA : 0 < A) (v : Fin S.dimension → ℝ) :
    ‖S.dual v‖ ≤ A * S.test A v := by
  rw [mul_comm, ← div_le_iff₀ hA, ← scaledNorm_apply (F := E →L[ℝ] ℝ) hA S.dual v]
  exact component_le_maxTest (S.components A) (.inl 1) v

theorem feature_le (A : ℝ) (hA : 0 < A) (v : Fin S.dimension → ℝ) :
    ‖S.feature v‖ ≤ A * S.test A v := by
  rw [mul_comm, ← div_le_iff₀ hA, ← scaledNorm_apply hA S.feature v]
  exact component_le_maxTest (S.components A) (.inl 2) v

theorem comparison_le (A : ℝ) (h : Fin (j + 1)) (v : Fin S.dimension → ℝ) :
    S.comparison h v ≤ S.test A v :=
  component_le_maxTest (S.components A) (.inr (.inl h)) v

theorem spatial_le (A : ℝ) (h : Fin (j + 1)) (v : Fin S.dimension → ℝ) :
    S.spatial h v ≤ S.test A v :=
  component_le_maxTest (S.components A) (.inr (.inr h)) v

/-- The sign space depends on the dimension of this particular list. -/
noncomputable def signs : FiniteLaw (Fin S.dimension → Bool) :=
  FiniteLaw.uniform _

/-- Sum of conditional second moments of the individual components. -/
noncomputable def componentSecond (A : ℝ) : ℝ :=
  ∑ c, S.signs.mean (fun t => (S.components A c (fairSign t))^2)

theorem testSecond_le (A : ℝ) :
    S.signs.mean (fun t => (S.test A (fairSign t))^2) ≤ S.componentSecond A := by
  unfold componentSecond
  rw [← S.signs.mean_sum]
  exact S.signs.mean_mono fun t => maxTest_sq_le_sum_sq (S.components A) (fairSign t)

theorem primal_mem (M : Submodule ℝ E) (hdir : ∀ i, (S.rows i).direction ∈ M)
    (v : Fin S.dimension → ℝ) : S.primal v ∈ M := by
  rw [primal, linearCombination_apply]
  exact Submodule.sum_mem M fun i _ =>
    M.smul_mem _ (M.smul_mem _ (hdir i))

/-- The slot counting and actual fair-sign covariance supply the pairing
moment. The maximum bound supplies the second moment without variance. -/
noncomputable def toMomentTrial (A : ℝ) (hA : 0 < A) (hsecond : S.componentSecond A < 1) :
    MomentTrial E A :=
  MomentTrial.ofSlotRows S.rows S.signs fairSign fair_sign_covariance
    (fun i => (S.rows i).half_le_activation_of_uniform_offsets
      (S.site_bounds i).1 (S.site_bounds i).2 (S.offset i) (S.uniform_offset i) (S.occupied_iff i))
    S.total_mass (S.test A) A (S.primal_le A hA) (S.dual_le A hA)
    ((S.testSecond_le A).trans_lt hsecond)

theorem exists_passing (A : ℝ) (hA : 0 < A) (hsecond : S.componentSecond A < 1) :
    ∃ v : Fin S.dimension → ℝ, S.test A v = 1 ∧ 1 / 4 < S.dual v (S.primal v) :=
  (S.toMomentTrial A hA hsecond).exists_passing

end SignList

/-- An outer bound on component second moments gives a fixed first list in
the support, with no common dimension required across lists. -/
theorem exists_sign_list {L : Type*} [Fintype L] {j : ℕ}
    (law : FiniteLaw L) (lists : L → SignList Ω E H j) (A : ℝ)
    (h : law.mean (fun s => (lists s).componentSecond A) < 1) :
    ∃ s, 0 < law.weight s ∧ (lists s).componentSecond A < 1 :=
  law.exists_pos_weight_lt_of_mean_lt _ h

end Signs

#print axioms maxTest_sq_le_sum_sq
#print axioms exists_sign_list
#print axioms SignList.toMomentTrial
#print axioms SignList.exists_passing

end Maurey
