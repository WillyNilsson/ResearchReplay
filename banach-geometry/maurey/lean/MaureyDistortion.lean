import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Filter Set
open scoped NNReal Topology

namespace Maurey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bundled real seminorm with two-sided equivalence bounds is an
equivalent norm on the same real vector space. -/
def IsEquivalentNorm (p : Seminorm ℝ E) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x, a * ‖x‖ ≤ p x ∧ p x ≤ b * ‖x‖

theorem IsEquivalentNorm.eq_zero_iff {p : Seminorm ℝ E}
    (hp : IsEquivalentNorm p) (x : E) : p x = 0 ↔ x = 0 := by
  obtain ⟨a, _, ha, _, h⟩ := hp
  constructor
  · intro hx
    by_contra hn
    have := (h x).1
    rw [hx] at this
    exact (not_le_of_gt (mul_pos ha (norm_pos_iff.mpr hn))) this
  · rintro rfl
    exact map_zero p

/-- The equivalent seminorm supplies Mathlib's normed-space core for
the norm data selected from it. -/
theorem IsEquivalentNorm.toCore {p : Seminorm ℝ E} (hp : IsEquivalentNorm p) :
    letI : Norm E := ⟨p⟩
    NormedSpace.Core ℝ E := by
  letI : Norm E := ⟨p⟩
  exact
    { norm_nonneg := apply_nonneg p
      norm_smul := map_smul_eq_mul p
      norm_triangle := map_add_le_add p
      norm_eq_zero_iff := hp.eq_zero_iff }

/-- Labels are numbered from zero. The first dyadic rate is one. -/
noncomputable def rate (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

theorem rate_pos (i : ℕ) : 0 < rate i := by
  unfold rate
  positivity

theorem rate_antitone : Antitone rate := by
  intro i j hij
  unfold rate
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem rate_le_one (i : ℕ) : rate i ≤ 1 :=
  (rate_antitone (Nat.zero_le i)).trans_eq (by simp [rate])

theorem rate_tendsto_zero : Tendsto rate atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- A family of passing primal/dual outcomes, fixed before a subspace is
queried. All cross-label tests are on the global families, including
pairs obtained from different subspaces. -/
structure SimultaneousTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  bound : ℝ
  one_le_bound : 1 ≤ bound
  pairs : ℕ → Set (E × (E →L[ℝ] ℝ))
  bounded : ∀ i p, p ∈ pairs i → ‖p.1‖ ≤ bound ∧ ‖p.2‖ ≤ bound
  self_pairing : ∀ i p, p ∈ pairs i → 1 / 4 < p.2 p.1
  cross_pairing : ∀ i j, i ≠ j → ∀ p ∈ pairs i, ∀ q ∈ pairs j,
    |q.2 p.1| ≤ rate (min i j) / 8
  in_subspace : ∀ i (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
    ∃ p ∈ pairs i, p.1 ∈ M

namespace SimultaneousTests

variable (T : SimultaneousTests E)

private noncomputable def evaluation (f : E →L[ℝ] ℝ) : Seminorm ℝ E :=
  (normSeminorm ℝ ℝ).comp f.toLinearMap

private theorem evaluation_apply (f : E →L[ℝ] ℝ) (x : E) :
    evaluation f x = |f x| := rfl

private noncomputable def scale (c : ℝ) (p : Seminorm ℝ E) : Seminorm ℝ E :=
  Real.toNNReal c • p

private theorem scale_apply {c : ℝ} (hc : 0 ≤ c) (p : Seminorm ℝ E) (x : E) :
    scale c p x = c * p x := by
  change (↑(Real.toNNReal c) : ℝ) * p x = _
  rw [Real.coe_toNNReal _ hc]

private theorem seminorm_iSup_le {ι : Type*} (p : ι → Seminorm ℝ E) (q : Seminorm ℝ E)
    (h : ∀ i, p i ≤ q) : (⨆ i, p i) ≤ q := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    let := he
    rw [← sSup_range, Set.range_eq_empty, Seminorm.sSup_empty]
    exact bot_le
  | inr hn =>
    let := hn
    exact ciSup_le h

private theorem bound_pos : 0 < T.bound := lt_of_lt_of_le zero_lt_one T.one_le_bound

/-- The lower term in the norm from section 8.4. -/
noncomputable def floorCoeff (i : ℕ) : ℝ := rate i / (8 * T.bound)

private theorem floorCoeff_pos (i : ℕ) : 0 < T.floorCoeff i :=
  div_pos (rate_pos i) (mul_pos (by norm_num) T.bound_pos)

private theorem floorCoeff_le_bound (i : ℕ) : T.floorCoeff i ≤ T.bound := by
  have hb : 0 < T.bound := T.bound_pos
  apply (div_le_iff₀ (by positivity : 0 < 8 * T.bound)).mpr
  nlinarith [rate_le_one i, T.one_le_bound, sq_nonneg (T.bound - 1)]

/-- The section 8.4 norm before the common rescaling. -/
noncomputable def labelNorm (i : ℕ) : Seminorm ℝ E :=
  scale (T.floorCoeff i) (normSeminorm ℝ E) ⊔
    ⨆ p : T.pairs i, evaluation p.val.2

private theorem evaluation_le (i : ℕ) (p : T.pairs i) :
    evaluation p.val.2 ≤ scale T.bound (normSeminorm ℝ E) := by
  intro x
  rw [evaluation_apply, scale_apply T.bound_pos.le, coe_normSeminorm]
  exact ((p.val.2).le_opNorm x).trans' (by rw [Real.norm_eq_abs]) |>.trans
    (mul_le_mul_of_nonneg_right (T.bounded i p.val p.property).2 (norm_nonneg x))

theorem labelNorm_lower (i : ℕ) (x : E) : T.floorCoeff i * ‖x‖ ≤ T.labelNorm i x := by
  have h := (le_sup_left : scale (T.floorCoeff i) (normSeminorm ℝ E) ≤ T.labelNorm i) x
  rwa [scale_apply (T.floorCoeff_pos i).le, coe_normSeminorm] at h

theorem labelNorm_le (i : ℕ) : T.labelNorm i ≤ scale T.bound (normSeminorm ℝ E) := by
  apply sup_le
  · intro x
    rw [scale_apply T.bound_pos.le, scale_apply (T.floorCoeff_pos i).le, coe_normSeminorm]
    exact mul_le_mul_of_nonneg_right (T.floorCoeff_le_bound i) (norm_nonneg x)
  · exact seminorm_iSup_le _ _ (T.evaluation_le i)

private theorem evaluation_le_labelNorm (i : ℕ) (p : T.pairs i) :
    evaluation p.val.2 ≤ T.labelNorm i :=
  (le_ciSup (f := fun q : T.pairs i => evaluation q.val.2)
    ⟨scale T.bound (normSeminorm ℝ E), forall_mem_range.mpr (T.evaluation_le i)⟩ p).trans le_sup_right

/-- The common background norm before common rescaling. -/
noncomputable def background : Seminorm ℝ E := ⨆ i, T.labelNorm i

theorem labelNorm_le_background (i : ℕ) : T.labelNorm i ≤ T.background :=
  le_ciSup (f := T.labelNorm)
    ⟨scale T.bound (normSeminorm ℝ E), forall_mem_range.mpr T.labelNorm_le⟩ i

theorem background_le : T.background ≤ scale T.bound (normSeminorm ℝ E) :=
  seminorm_iSup_le _ _ T.labelNorm_le

theorem labelNorm_equivalent (i : ℕ) : IsEquivalentNorm (T.labelNorm i) :=
  ⟨T.floorCoeff i, T.bound, T.floorCoeff_pos i, T.bound_pos, fun x =>
    ⟨T.labelNorm_lower i x, T.labelNorm_le i x |>.trans_eq
      (scale_apply T.bound_pos.le (normSeminorm ℝ E) x)⟩⟩

theorem background_equivalent : IsEquivalentNorm T.background :=
  ⟨T.floorCoeff 0, T.bound, T.floorCoeff_pos 0, T.bound_pos, fun x =>
    ⟨(T.labelNorm_lower 0 x).trans (T.labelNorm_le_background 0 x), T.background_le x |>.trans_eq
      (scale_apply T.bound_pos.le (normSeminorm ℝ E) x)⟩⟩

theorem cross_labelNorm (i j : ℕ) (hij : i ≠ j) (p : T.pairs i) :
    T.labelNorm j p.val.1 ≤ rate (min i j) / 8 := by
  rw [labelNorm, Seminorm.sup_apply]
  apply max_le
  · rw [scale_apply (T.floorCoeff_pos j).le, coe_normSeminorm]
    calc
      _ ≤ T.floorCoeff j * T.bound :=
        mul_le_mul_of_nonneg_left (T.bounded i p.val p.property).1 (T.floorCoeff_pos j).le
      _ = rate j / 8 := by unfold floorCoeff; field_simp [T.bound_pos.ne']
      _ ≤ rate (min i j) / 8 :=
        div_le_div_of_nonneg_right (rate_antitone (min_le_right i j)) (by norm_num)
  · rw [Seminorm.iSup_apply
      ⟨scale T.bound (normSeminorm ℝ E), forall_mem_range.mpr (T.evaluation_le j)⟩]
    refine Real.iSup_le (fun q => ?_) (div_nonneg (rate_pos _).le (by norm_num))
    exact T.cross_pairing i j hij p.val p.property q.val q.property

theorem self_labelNorm (i : ℕ) (p : T.pairs i) :
    1 / 4 < T.labelNorm i p.val.1 := by
  refine (T.self_pairing i p.val p.property).trans_le ?_
  exact (le_abs_self _).trans (T.evaluation_le_labelNorm i p p.val.1)

theorem background_eq_labelNorm (i : ℕ) (p : T.pairs i) :
    T.background p.val.1 = T.labelNorm i p.val.1 := by
  apply le_antisymm _ (T.labelNorm_le_background i p.val.1)
  rw [background, Seminorm.iSup_apply
    ⟨scale T.bound (normSeminorm ℝ E), forall_mem_range.mpr T.labelNorm_le⟩]
  apply ciSup_le
  intro j
  by_cases h : i = j
  · rw [← h]
  · refine (T.cross_labelNorm i j h p).trans ?_
    have hrate := rate_le_one (min i j)
    have hself := T.self_labelNorm i p
    linarith

private theorem normalize_in_background (i : ℕ) (M : Submodule ℝ E)
    (hM : ¬ FiniteDimensional ℝ M) :
    ∃ x ∈ M, T.background x = 1 ∧ T.labelNorm i x = 1 ∧
      ∀ j, i ≠ j → T.labelNorm j x ≤ rate (min i j) / 2 := by
  obtain ⟨p, hp, hpM⟩ := T.in_subspace i M hM
  let w : T.pairs i := ⟨p, hp⟩
  have hself : 1 / 4 < T.labelNorm i p.1 := T.self_labelNorm i w
  have hpos : 0 < T.labelNorm i p.1 := lt_trans (by norm_num) hself
  have hback : T.background p.1 = T.labelNorm i p.1 := T.background_eq_labelNorm i w
  let x := (T.labelNorm i p.1)⁻¹ • p.1
  refine ⟨x, M.smul_mem _ hpM, ?_, ?_, ?_⟩
  · dsimp [x]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hback,
      inv_mul_cancel₀ hpos.ne']
  · dsimp [x]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · intro j hij
    dsimp [x]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
    apply (div_le_iff₀ hpos).mpr
    have hc : T.labelNorm j p.1 ≤ rate (min i j) / 8 := T.cross_labelNorm i j hij w
    have hr := rate_pos (min i j)
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hself.le)]

private theorem equivalent_scale {c : ℝ} (hc : 0 < c) {p : Seminorm ℝ E}
    (hp : IsEquivalentNorm p) : IsEquivalentNorm (scale c p) := by
  obtain ⟨a, b, ha, hb, h⟩ := hp
  refine ⟨c * a, c * b, mul_pos hc ha, mul_pos hc hb, fun x => ?_⟩
  rw [scale_apply hc.le, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (h x).1 hc.le, mul_le_mul_of_nonneg_left (h x).2 hc.le⟩

include T in
/-- A single sequence of equivalent norms, dominated by one background
norm and the original norm, has the sequential distortion witnesses
for every label in every infinite-dimensional subspace. -/
theorem exists_sequential_norms :
    ∃ (L : ℕ → Seminorm ℝ E) (N : Seminorm ℝ E),
      (∀ i, IsEquivalentNorm (L i)) ∧ IsEquivalentNorm N ∧
      (∀ i, L i ≤ N) ∧ (∀ x, N x ≤ ‖x‖) ∧
      ∀ i (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
        ∃ x ∈ M, N x = 1 ∧ L i x = 1 ∧ ∀ j, i ≠ j → L j x ≤ rate (min i j) / 2 := by
  have hA := T.bound_pos
  let L : ℕ → Seminorm ℝ E := fun i => scale T.bound⁻¹ (T.labelNorm i)
  let N := scale T.bound⁻¹ T.background
  refine ⟨L, N, fun i => equivalent_scale (inv_pos.mpr hA) (T.labelNorm_equivalent i),
    equivalent_scale (inv_pos.mpr hA) T.background_equivalent, ?_, ?_, ?_⟩
  · intro i x
    change scale T.bound⁻¹ (T.labelNorm i) x ≤ scale T.bound⁻¹ T.background x
    rw [scale_apply (inv_nonneg.mpr hA.le), scale_apply (inv_nonneg.mpr hA.le)]
    exact mul_le_mul_of_nonneg_left (T.labelNorm_le_background i x) (inv_nonneg.mpr hA.le)
  · intro x
    change scale T.bound⁻¹ T.background x ≤ _
    rw [scale_apply (inv_nonneg.mpr hA.le)]
    have hx := T.background_le x
    rw [scale_apply hA.le, coe_normSeminorm] at hx
    calc
      _ ≤ T.bound⁻¹ * (T.bound * ‖x‖) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hA.le)
      _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
  · intro i M hM
    obtain ⟨x, hx, hg, hi, hother⟩ := T.normalize_in_background i M hM
    have he (p : Seminorm ℝ E) : scale T.bound⁻¹ p (T.bound • x) = p x := by
      rw [scale_apply (inv_nonneg.mpr hA.le), map_smul_eq_mul, Real.norm_of_nonneg hA.le,
        ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
    exact ⟨T.bound • x, M.smul_mem _ hx, (he _).trans hg, (he _).trans hi,
      fun j hij => (he _).le.trans (hother j hij)⟩

end SimultaneousTests

/-- Arbitrary distortion measured on the original unit sphere. The norm is
selected for the threshold before the subspace is quantified. -/
def ArbitrarilyDistortable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ threshold : ℝ, 1 < threshold → ∃ L : Seminorm ℝ E, IsEquivalentNorm L ∧
    ∀ M : Submodule ℝ E, ¬ FiniteDimensional ℝ M →
      ∃ x ∈ M, ∃ y ∈ M, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ threshold * L y < L x

theorem SimultaneousTests.arbitraryDistortion (T : SimultaneousTests E) :
    ArbitrarilyDistortable E := by
  obtain ⟨L, N, hL, hN, _, hupper, hseq⟩ := T.exists_sequential_norms
  obtain ⟨a, _, ha, _, hlower⟩ := hN
  intro threshold hthreshold
  have hthresholdPos : 0 < threshold := lt_trans zero_lt_one hthreshold
  have hsmall : ∃ i, rate i < a / threshold :=
    (rate_tendsto_zero.eventually (gt_mem_nhds (div_pos ha hthresholdPos))).exists
  obtain ⟨i, hi⟩ := hsmall
  refine ⟨L i, hL i, ?_⟩
  intro M hM
  obtain ⟨u, huM, huN, huL, _⟩ := hseq i M hM
  obtain ⟨v, hvM, hvN, _, hvL⟩ := hseq (i + 1) M hM
  have hu : 1 ≤ ‖u‖ := by simpa only [huN] using hupper u
  have hv : 1 ≤ ‖v‖ := by simpa only [hvN] using hupper v
  have hup : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu
  have hvp : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv
  have hnorm (z : E) (hz : 0 < ‖z‖) : ‖(‖z‖⁻¹ • z)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']
  refine ⟨‖u‖⁻¹ • u, M.smul_mem _ huM, ‖v‖⁻¹ • v, M.smul_mem _ hvM,
    hnorm u hup, hnorm v hvp, ?_⟩
  have high : a ≤ L i (‖u‖⁻¹ • u) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hup.le), huL, mul_one]
    rw [← one_div, le_div_iff₀ hup]
    simpa only [huN] using (hlower u).1
  have low : L i (‖v‖⁻¹ • v) ≤ rate i / 2 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le)]
    have hcross := hvL i (by omega : i + 1 ≠ i)
    rw [min_eq_right (Nat.le_succ i)] at hcross
    exact (mul_le_of_le_one_left (apply_nonneg _ _) (inv_le_one_of_one_le₀ hv)).trans hcross
  refine (mul_le_mul_of_nonneg_left low hthresholdPos.le).trans_lt (lt_of_lt_of_le ?_ high)
  have := (lt_div_iff₀ hthresholdPos).mp hi
  nlinarith [mul_pos hthresholdPos (rate_pos i)]

#print axioms SimultaneousTests.exists_sequential_norms
#print axioms SimultaneousTests.arbitraryDistortion

end Maurey
