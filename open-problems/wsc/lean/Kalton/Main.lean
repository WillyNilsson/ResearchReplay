import Kalton.Exchange

/-!
# Sharp stable metrization of separable reflexive spaces

The metric structure in the conclusion lives on the very same set. No
linearity or translation invariance of the new distance is asserted.
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace

namespace Kalton

/-- Two families of distances have the indicated successive limits. The
first family of inner limits is computed with the first index varying. -/
def Iterated {A : Type*} (d : A → A → ℝ) (X Y : ℕ → A)
    (U V : Filter ℕ) (u v : ℕ → ℝ) (a b : ℝ) : Prop :=
  (∀ j, Tendsto (fun i ↦ d (X i) (Y j)) U (𝓝 (u j))) ∧ Tendsto u V (𝓝 a) ∧
  (∀ i, Tendsto (fun j ↦ d (X i) (Y j)) V (𝓝 (v i))) ∧ Tendsto v U (𝓝 b)

/-- Kalton's ordinary double limit formulation of stability. -/
def Stable {A : Type*} (d : A → A → ℝ) : Prop :=
  ∀ (X Y : ℕ → A) (u v : ℕ → ℝ) (a b : ℝ),
    Iterated d X Y atTop atTop u v a b → a = b

/-- Ultrafilter formulation with a bounded matrix of cross distances. -/
def StableU {A : Type*} (d : A → A → ℝ) : Prop :=
  ∀ (X Y : ℕ → A), BddAbove (range (fun p : ℕ × ℕ ↦ d (X p.1) (Y p.2))) →
    ∀ (U V : Ultrafilter ℕ) (u v : ℕ → ℝ) (a b : ℝ),
      Iterated d X Y U V u v a b → a = b

/-- Extract the distance of an explicitly specified metric structure. -/
def distance {A : Type*} (m : MetricSpace A) : A → A → ℝ :=
  @dist A m.toPseudoMetricSpace.toDist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace System
variable (S : System E)

theorem exchange_bound (hr : ReflexiveSpace E) {X Y : ℕ → E}
    (hX : NormBounded X) (hY : NormBounded Y) {U V : Ultrafilter ℕ}
    {u v : ℕ → ℝ} {a b : ℝ} (h : Iterated S.rho X Y U V u v a b) : b ≤ a := by
  obtain ⟨hu, ha, hv, hb⟩ := h
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : 0 < ε/2 := by linarith
  have hh : ∀ᶠ j in V, ∀ᶠ i in U, S.rho (X i) (Y j) < a + ε/2 := by
    filter_upwards [ha.eventually_lt_const (show a < a + ε/2 by linarith)] with j hj
    exact (hu j).eventually_lt_const hj
  apply le_of_tendsto hb
  filter_upwards [S.exchange hr hX hY hh he] with i hi
  linarith [le_of_tendsto (hv i) hi]

theorem iterated_eq (hr : ReflexiveSpace E) {X Y : ℕ → E}
    (hX : NormBounded X) (hY : NormBounded Y) {U V : Ultrafilter ℕ}
    {u v : ℕ → ℝ} {a b : ℝ} (h : Iterated S.rho X Y U V u v a b) : a = b := by
  refine le_antisymm ?_ (S.exchange_bound hr hX hY h)
  apply S.exchange_bound hr hY hX (U := V) (V := U) (u := v) (v := u)
  obtain ⟨hu, ha, hv, hb⟩ := h
  refine ⟨fun i ↦ ?_, hb, fun j ↦ ?_, ha⟩
  · simpa only [S.comm (X i)] using hv i
  · simpa only [S.comm _ (Y j)] using hu j

theorem bounded_of_anchor {X : ℕ → E} {z : E} (h : BddAbove (range fun i ↦ S.rho (X i) z)) :
    NormBounded X := by
  obtain ⟨M, hM⟩ := h
  refine ⟨3 * |M| + ‖z‖ + 1, by positivity, fun i ↦ ?_⟩
  have hm : S.rho (X i) z ≤ M := hM ⟨i, rfl⟩
  linarith [norm_le_norm_sub_add (X i) z, S.lower (X i) z, le_abs_self M]

theorem stableU (hr : ReflexiveSpace E) : StableU S.rho := by
  intro X Y hb U V u v a b h
  obtain ⟨M, hM⟩ := hb
  refine S.iterated_eq hr ?_ ?_ (U := U) (V := V) h
  · apply S.bounded_of_anchor (z := Y 0)
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hM ⟨(i, 0), rfl⟩
  · apply S.bounded_of_anchor (z := X 0)
    refine ⟨M, ?_⟩
    rintro _ ⟨j, rfl⟩
    change S.rho (Y j) (X 0) ≤ M
    rw [S.comm]
    exact hM ⟨(0, j), rfl⟩

theorem stable (hr : ReflexiveSpace E) : Stable S.rho := by
  rintro X Y u v a b ⟨hu, ha, hv, hb⟩
  have hX := S.bounded_of_anchor (hu 0).bddAbove_range
  have hY : NormBounded Y := by
    apply S.bounded_of_anchor (z := X 0)
    simpa only [S.comm (X 0)] using (hv 0).bddAbove_range
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  exact S.iterated_eq hr hX hY (U := U) (V := U) (u := u) (v := v)
    ⟨fun j ↦ (hu j).mono_left hU, ha.mono_left hU, fun i ↦ (hv i).mono_left hU, hb.mono_left hU⟩

end System

/-- Every separable reflexive real normed space admits a stable metric
between one third of its distance and its distance. -/
theorem stable_metrization (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    ∃ m : MetricSpace E, Stable (distance m) ∧ StableU (distance m) ∧
      ∀ x y : E, ‖x - y‖ / 3 ≤ distance m x y ∧ distance m x y ≤ ‖x - y‖ := by
  obtain ⟨S⟩ := exists_system (E := E) hr
  exact ⟨S.metric, S.stable hr, S.stableU hr, fun x y ↦ ⟨S.lower x y, S.upper x y⟩⟩

end Kalton
