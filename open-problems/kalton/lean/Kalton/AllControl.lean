import Kalton.Arbitrary
import Kalton.Control

/-!
# Metric transforms at arbitrary density

A strictly ordered pair of putative iterated limits forces the original
two families to be bounded. Their profiles then give a common value.
-/
noncomputable section
open Set Filter Topology
namespace Kalton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bands
variable (B : Bands E)
theorem bounded_of_low (hr : ReflexiveSpace E) {X Y : ℕ → E} {t : ℝ}
    (h : ∀ᶠ j in atTop, ∀ᶠ i in atTop, B.rho (X i) (Y j) < t) :
    NormBounded X ∧ NormBounded Y := by
  obtain ⟨j, hj⟩ := h.exists
  have hb : NormBounded X := B.bounded_of_anchor hr
    (isBoundedUnder_of_eventually_le (hj.mono fun _ h' ↦ h'.le)).bddAbove_range
  refine ⟨hb, ?_⟩
  obtain ⟨M, _, hM⟩ := hb
  have hy : ∀ᶠ k in atTop, ‖Y k‖ ≤ 3*t + M := by
    filter_upwards [h] with k hk
    obtain ⟨i, hi⟩ := hk.exists
    have hl := B.lower hr (X i) (Y k)
    rw [norm_sub_rev] at hl
    linarith [hM i, norm_le_norm_sub_add (Y k) (X i)]
  obtain ⟨R, hR⟩ := (isBoundedUnder_of_eventually_le hy).bddAbove_range
  exact ⟨|R| + 1, by positivity, fun k ↦
    (hR (mem_range_self k)).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem transform_bound (hr : ReflexiveSpace E) {h : ℝ → ℝ} (hm : Monotone h)
    (hc : Continuous h) {X Y : ℕ → E} {u v : ℕ → ℝ} {a b : ℝ}
    (ht : Iterated (fun x y ↦ h (B.rho x y)) X Y atTop atTop u v a b) : b ≤ a := by
  obtain ⟨hu, ha, hv, hb⟩ := ht
  by_contra! hab
  obtain ⟨p, hap, hpb⟩ := exists_between hab
  have hl : ∀ᶠ j in atTop, ∀ᶠ i in atTop, h (B.rho (X i) (Y j)) < p := by
    filter_upwards [ha.eventually_lt_const hap] with j hj
    exact (hu j).eventually_lt_const hj
  have hh : ∀ᶠ i in atTop, ∀ᶠ j in atTop, p < h (B.rho (X i) (Y j)) := by
    filter_upwards [hb.eventually_const_lt hpb] with i hi
    exact (hv i).eventually_const_lt hi
  obtain ⟨j₀, hj₀⟩ := hl.exists
  obtain ⟨i₀, hi₀⟩ := hj₀.exists
  obtain ⟨i₁, hi₁⟩ := hh.exists
  obtain ⟨j₁, hj₁⟩ := hi₁.exists
  have hmid := intermediate_value_univ (B.rho (X i₀) (Y j₀)) (B.rho (X i₁) (Y j₁)) hc
  obtain ⟨s, hs⟩ := hmid (show p ∈ _ from ⟨hi₀.le, hj₁.le⟩)
  have hs' : ∀ᶠ j in atTop, ∀ᶠ i in atTop, B.rho (X i) (Y j) < s :=
    hl.mono (fun _ hj ↦ hj.mono (fun _ hi ↦ hm.reflect_lt (hi.trans_eq hs.symm)))
  obtain ⟨hX, hY⟩ := B.bounded_of_low hr hs'
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  exact hab.ne (B.transforms_eq hr hc hX hY (U := U) (V := U)
    ⟨fun j ↦ (hu j).mono_left hU, ha.mono_left hU, fun i ↦ (hv i).mono_left hU,
      hb.mono_left hU⟩)

theorem stable_transform (hr : ReflexiveSpace E) {h : ℝ → ℝ} (hm : Monotone h)
    (hc : Continuous h) : Stable (fun x y ↦ h (B.rho x y)) := by
  intro X Y u v a b ht
  refine le_antisymm ?_ (B.transform_bound hr hm hc ht)
  apply B.transform_bound hr hm hc (X := Y) (Y := X) (u := v) (v := u)
  obtain ⟨hu, ha, hv, hb⟩ := ht
  refine ⟨fun i ↦ ?_, hb, fun j ↦ ?_, ha⟩
  · simpa only [B.comm (X i)] using hv i
  · simpa only [B.comm _ (Y j)] using hu j

end Bands

variable {h : ℝ → ℝ}

theorem Bands.rho_nonneg (B : Bands E) (x y : E) : 0 ≤ B.rho x y :=
  B.gap_nonneg _ _

def Bands.transformed (B : Bands E) (hr : ReflexiveSpace E) (g : Gauge h) : MetricSpace E where
  dist x y := h (B.rho x y)
  dist_self x := by rw [B.self hr, g.zero]
  dist_comm x y := by rw [B.comm]
  dist_triangle x y z := (g.mono (B.triangle x y z)).trans
    (g.subadd _ _ (B.rho_nonneg x y) (B.rho_nonneg y z))
  eq_of_dist_eq_zero := by
    intro x y he
    apply B.sep hr
    exact le_antisymm (le_of_not_gt (fun ht ↦ (g.pos _ ht).ne he.symm)) (B.rho_nonneg x y)

theorem gauge_upper_all (g : Gauge h) (lo : ℝ → ℝ)
    (ht : ∀ t : ℝ, 0 ≤ t → lo (3*t) ≤ h t) (hr : ReflexiveSpace E) :
    ∃ m : MetricSpace E, Stable (distance m) ∧
      ∀ x y : E, lo ‖x-y‖ ≤ distance m x y ∧ distance m x y ≤ h ‖x-y‖ := by
  obtain ⟨B⟩ := bands_exist hr
  refine ⟨B.transformed hr g, B.stable_transform hr g.mono g.cont, fun x y ↦ ?_⟩
  have hl := ht (‖x-y‖/3) (by positivity)
  rw [show 3 * (‖x-y‖ / 3) = ‖x-y‖ by ring] at hl
  exact ⟨hl.trans (g.mono (B.lower hr x y)), g.mono (B.upper hr x y)⟩

/-- A lower control is universally achievable with the prescribed
upper control exactly when it passes the three-to-one scale test.
It suffices to test a single separable reflexive space. -/
theorem optimal_controls_all (g : Gauge h) (lo : ℝ → ℝ) :
    (∀ t : ℝ, 0 ≤ t → lo (3*t) ≤ h t) ↔
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F],
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F) →
        ∃ m : MetricSpace F, Stable (distance m) ∧
          ∀ x y : F, lo ‖x-y‖ ≤ distance m x y ∧ distance m x y ≤ h ‖x-y‖ := by
  constructor
  · intro ht F _ _ hr
    exact gauge_upper_all g lo ht hr
  · intro hf t ht
    obtain ⟨m, hs, hd⟩ := hf Sharp.Space Sharp.refl
    exact Sharp.controls hs id lo h hd ht

end Kalton
