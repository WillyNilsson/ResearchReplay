import MaureyDistortion

open Filter
open scoped Topology

namespace Maurey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every nonzero direction of a requested finite-dimensional subspace has a
positive multiple among the passing outcomes of its label. This isolates the
extra coverage demanded of the higher-dimensional frame argument. -/
def SimultaneousTests.HasFrameCoverage (T : SimultaneousTests E) : Prop :=
  ∀ i (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
    ∀ d : ℕ, 0 < d → ∃ V : Submodule ℝ E,
      V ≤ M ∧ FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
      ∀ x ∈ V, x ≠ 0 → ∃ c : ℝ, 0 < c ∧
        ∃ f : E →L[ℝ] ℝ, (c • x, f) ∈ T.pairs i

/-- The norm comparison on an entire frame, conditional on the extra
coverage hypothesis. This conclusion does not assert complementability. -/
theorem SimultaneousTests.exists_norms_on_frames (T : SimultaneousTests E)
    (hframes : T.HasFrameCoverage) :
    ∃ (L : ℕ → Seminorm ℝ E) (N : Seminorm ℝ E),
      (∀ i, IsEquivalentNorm (L i)) ∧ IsEquivalentNorm N ∧ (∀ i, L i ≤ N) ∧
      ∀ i (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
        ∀ d : ℕ, 0 < d → ∃ V : Submodule ℝ E, V ≤ M ∧
          FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
          ∀ x ∈ V, L i x = N x ∧
            ∀ j, i ≠ j → L j x ≤ (rate (min i j) / 2) * N x := by
  refine ⟨T.labelNorm, T.background, T.labelNorm_equivalent, T.background_equivalent,
    T.labelNorm_le_background, ?_⟩
  intro i M hM d hd
  obtain ⟨V, hVM, hfinite, hdim, hrays⟩ := hframes i M hM d hd
  refine ⟨V, hVM, hfinite, hdim, ?_⟩
  intro x hx
  by_cases hzero : x = 0
  · subst x
    simp
  obtain ⟨c, hc, f, hp⟩ := hrays x hx hzero
  let p : T.pairs i := ⟨(c • x, f), hp⟩
  have hscale (q : Seminorm ℝ E) : q (c • x) = c * q x := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le]
  have hEq : T.background (c • x) = T.labelNorm i (c • x) :=
    T.background_eq_labelNorm i p
  have hself : 1 / 4 < T.background (c • x) :=
    (T.self_labelNorm i p).trans_le (T.labelNorm_le_background i (c • x))
  constructor
  · rw [hscale, hscale] at hEq
    exact (mul_left_cancel₀ hc.ne' hEq).symm
  · intro j hij
    have hcross : T.labelNorm j (c • x) ≤ rate (min i j) / 8 := T.cross_labelNorm i j hij p
    have hr := rate_pos (min i j)
    have hprod : rate (min i j) / 8 ≤ (rate (min i j) / 2) * T.background (c • x) := by
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hself.le)]
    have hh := hcross.trans hprod
    rw [hscale, hscale, mul_left_comm (rate (min i j) / 2)] at hh
    exact (mul_le_mul_iff_right₀ hc).mp hh

/-- Pass to strictly increasing labels whose dyadic errors meet any
prescribed positive sequence of tolerances. -/
theorem exists_labels_below_tolerances (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ labels : ℕ → ℕ, StrictMono labels ∧ ∀ i, rate (labels i) / 2 ≤ ε i := by
  have he (i : ℕ) : ∃ k : ℕ, ∀ n ≥ k, rate n < ε i :=
    eventually_atTop.mp (rate_tendsto_zero.eventually (gt_mem_nhds (hε i)))
  choose cutoff hcutoff using he
  let labels : ℕ → ℕ := Nat.rec (cutoff 0) (fun i a => max (a + 1) (cutoff (i + 1)))
  have hstep (i : ℕ) : labels i < labels (i + 1) :=
    Nat.lt_of_succ_le (le_max_left _ _)
  have hge (i : ℕ) : cutoff i ≤ labels i := by
    cases i with
    | zero => rfl
    | succ i => exact le_max_right _ _
  refine ⟨labels, strictMono_nat_of_lt_succ hstep, fun i => ?_⟩
  have hlt := hcutoff i (labels i) (hge i)
  linarith [rate_pos (labels i)]

/-- The frame conclusion with a single background norm and any prescribed
positive errors. Only the sequence of labels depends on the errors. -/
theorem SimultaneousTests.exists_background_for_prescribed_errors
    (T : SimultaneousTests E) (hframes : T.HasFrameCoverage) :
    ∃ N : Seminorm ℝ E, IsEquivalentNorm N ∧
      ∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) →
        ∃ L : ℕ → Seminorm ℝ E, (∀ i, IsEquivalentNorm (L i)) ∧ (∀ i, L i ≤ N) ∧
          ∀ i (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
            ∀ d : ℕ, 0 < d → ∃ V : Submodule ℝ E, V ≤ M ∧
              FiniteDimensional ℝ V ∧ Module.finrank ℝ V = d ∧
              ∀ x ∈ V, L i x = N x ∧
                ∀ j, i ≠ j → L j x ≤ ε (min i j) * N x := by
  obtain ⟨L, N, hL, hN, hdom, hW⟩ := T.exists_norms_on_frames hframes
  refine ⟨N, hN, fun ε hε => ?_⟩
  obtain ⟨l, hl, hle⟩ := exists_labels_below_tolerances ε hε
  refine ⟨L ∘ l, fun i => hL (l i), fun i => hdom (l i), ?_⟩
  intro i M hM d hd
  obtain ⟨V, hVM, hfin, hdim, hV⟩ := hW (l i) M hM d hd
  refine ⟨V, hVM, hfin, hdim, fun x hx => ⟨(hV x hx).1, ?_⟩⟩
  intro j hij
  have hmin : min (l i) (l j) = l (min i j) := by
    rcases le_total i j with hij' | hji
    · rw [min_eq_left hij', min_eq_left (hl.monotone hij')]
    · rw [min_eq_right hji, min_eq_right (hl.monotone hji)]
  have he := (hV x hx).2 (l j) (fun h => hij (hl.injective h))
  rw [hmin] at he
  exact he.trans (mul_le_mul_of_nonneg_right (hle (min i j)) (apply_nonneg N x))

#print axioms SimultaneousTests.exists_norms_on_frames
#print axioms SimultaneousTests.exists_background_for_prescribed_errors

end Maurey
