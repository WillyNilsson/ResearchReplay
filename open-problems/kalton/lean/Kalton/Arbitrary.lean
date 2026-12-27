import Kalton.Moving

/-!
# Sharp stable metrization at arbitrary density

All projections and all profile bounds are constructed inside the proof.
No hypothesis about a basis, the density, or an approximation property
of the given space is used.
-/
noncomputable section
open Set Filter Topology
namespace Kalton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Bands
open Profile
variable (B : Bands E)

def rho (x y : E) := B.gap (pt x) (pt y)

theorem lower (hr : ReflexiveSpace E) (x y : E) : ‖x-y‖/3 ≤ B.rho x y := B.gap_lower hr x y
theorem upper (hr : ReflexiveSpace E) (x y : E) : B.rho x y ≤ ‖x-y‖ := B.gap_upper hr x y
theorem comm (x y : E) : B.rho x y = B.rho y x := B.gap_comm _ _
theorem triangle (x y z : E) : B.rho x z ≤ B.rho x y + B.rho y z := B.gap_tri _ _ _

theorem self (hr : ReflexiveSpace E) (x : E) : B.rho x x = 0 := by
  refine le_antisymm ?_ (B.gap_nonneg _ _)
  exact (B.upper hr _ _).trans (by simp)

theorem sep (hr : ReflexiveSpace E) {x y : E} (h : B.rho x y = 0) : x = y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith [B.lower hr x y,norm_nonneg (x-y)]

def metric (hr : ReflexiveSpace E) : MetricSpace E where
  dist := B.rho
  dist_self := B.self hr
  dist_comm := B.comm
  dist_triangle := B.triangle
  eq_of_dist_eq_zero := B.sep hr

/-- An iterated limit of any continuous transform on two bounded
families is the same transform of the gap of their profiles. -/
theorem first_limit (hr : ReflexiveSpace E) {h : ℝ → ℝ} (hc : Continuous h)
    {X Y : ℕ → E} {P Q : Profile E} {U V : Ultrafilter ℕ}
    (hx : Approaches U X P) (hy : Approaches V Y Q) {u : ℕ → ℝ} {a : ℝ}
    (hu : ∀ j, Tendsto (fun i ↦ h (B.rho (X i) (Y j))) U (𝓝 (u j)))
    (ha : Tendsto u V (𝓝 a)) : a = h (B.gap P Q) := by
  have he (j : ℕ) : u j = h (B.gap (pt (Y j)) P) := by
    rw [B.gap_comm]
    exact tendsto_nhds_unique (hu j) ((hc.tendsto _).comp (B.exchange hr hx (pt (Y j))))
  rw [B.gap_comm]
  exact tendsto_nhds_unique_of_eventuallyEq ha ((hc.tendsto _).comp (B.exchange hr hy P))
    (Eventually.of_forall he)

theorem transforms_eq (hr : ReflexiveSpace E) {h : ℝ → ℝ} (hc : Continuous h)
    {X Y : ℕ → E} (hX : NormBounded X) (hY : NormBounded Y) {U V : Ultrafilter ℕ}
    {u v : ℕ → ℝ} {a b : ℝ}
    (hlim : Iterated (fun x y ↦ h (B.rho x y)) X Y U V u v a b) : a = b := by
  obtain ⟨P,hp⟩ := exists_profile hr hX U
  obtain ⟨Q,hq⟩ := exists_profile hr hY V
  obtain ⟨hu,ha,hv,hb⟩ := hlim
  refine (B.first_limit hr hc hp hq hu ha).trans ?_
  rw [B.gap_comm]
  symm
  apply B.first_limit hr hc hq hp _ hb
  intro i
  simpa only [B.comm (X i)] using hv i

theorem iterated_eq (hr : ReflexiveSpace E) {X Y : ℕ → E}
    (hX : NormBounded X) (hY : NormBounded Y) {U V : Ultrafilter ℕ}
    {u v : ℕ → ℝ} {a b : ℝ} (h : Iterated B.rho X Y U V u v a b) : a = b :=
  B.transforms_eq hr (h := id) continuous_id hX hY (U := U) (V := V) h

theorem bounded_of_anchor (hr : ReflexiveSpace E) {X : ℕ → E} {z : E} (h : BddAbove (range fun i ↦ B.rho (X i) z)) :
    NormBounded X := by
  obtain ⟨M, hM⟩ := h
  refine ⟨3 * |M| + ‖z‖ + 1, by positivity, fun i ↦ ?_⟩
  have hm : B.rho (X i) z ≤ M := hM ⟨i, rfl⟩
  linarith [norm_le_norm_sub_add (X i) z, B.lower hr (X i) z, le_abs_self M]

theorem stableU (hr : ReflexiveSpace E) : StableU B.rho := by
  intro X Y hb U V u v a b h
  obtain ⟨M, hM⟩ := hb
  refine B.iterated_eq hr ?_ ?_ (U := U) (V := V) h
  · apply B.bounded_of_anchor hr (z := Y 0)
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hM ⟨(i, 0), rfl⟩
  · apply B.bounded_of_anchor hr (z := X 0)
    refine ⟨M, ?_⟩
    rintro _ ⟨j, rfl⟩
    change B.rho (Y j) (X 0) ≤ M
    rw [B.comm]
    exact hM ⟨(0, j), rfl⟩

theorem stable (hr : ReflexiveSpace E) : Stable B.rho := by
  rintro X Y u v a b ⟨hu, ha, hv, hb⟩
  have hX := B.bounded_of_anchor hr (hu 0).bddAbove_range
  have hY : NormBounded Y := by
    apply B.bounded_of_anchor hr (z := X 0)
    simpa only [B.comm (X 0)] using (hv 0).bddAbove_range
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  exact B.iterated_eq hr hX hY (U := U) (V := U) (u := u) (v := v)
    ⟨fun j ↦ (hu j).mono_left hU, ha.mono_left hU, fun i ↦ (hv i).mono_left hU, hb.mono_left hU⟩

end Bands

/-- The factor-three conclusion for arbitrary real reflexive spaces. -/
theorem stable_metrization_all (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    ∃ m : MetricSpace E, Stable (distance m) ∧ StableU (distance m) ∧
      ∀ x y : E, ‖x - y‖ / 3 ≤ distance m x y ∧ distance m x y ≤ ‖x - y‖ := by
  obtain ⟨B⟩ := bands_exist (E := E) hr
  exact ⟨B.metric hr,B.stable hr,B.stableU hr,fun x y ↦ ⟨B.lower hr _ _, B.upper hr _ _⟩⟩

end Kalton
