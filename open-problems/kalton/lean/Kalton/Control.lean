import Kalton.Sharp

/-!
# Optimal upper and lower control functions

Every increasing continuous metric transform can be applied to the
constructed metric. The proof of stability treats bounded transforms too.
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace

namespace Kalton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace System
variable (S : System E)

theorem bounded_of_low {X Y : ℕ → E} {t : ℝ}
    (h : ∀ᶠ j in atTop, ∀ᶠ i in atTop, S.rho (X i) (Y j) < t) :
    NormBounded X ∧ NormBounded Y := by
  obtain ⟨j, hj⟩ := h.exists
  have hb : NormBounded X := S.bounded_of_anchor
    (isBoundedUnder_of_eventually_le (hj.mono fun _ h' ↦ h'.le)).bddAbove_range
  refine ⟨hb, ?_⟩
  obtain ⟨M, _, hM⟩ := hb
  have hy : ∀ᶠ k in atTop, ‖Y k‖ ≤ 3*t + M := by
    filter_upwards [h] with k hk
    obtain ⟨i, hi⟩ := hk.exists
    have hl := S.lower (X i) (Y k)
    rw [norm_sub_rev] at hl
    linarith [hM i, norm_le_norm_sub_add (Y k) (X i)]
  obtain ⟨R, hR⟩ := (isBoundedUnder_of_eventually_le hy).bddAbove_range
  exact ⟨|R| + 1, by positivity, fun k ↦
    (hR (mem_range_self k)).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem transform_bound (hr : ReflexiveSpace E) {h : ℝ → ℝ} (hm : Monotone h)
    (hc : Continuous h) {X Y : ℕ → E} {u v : ℕ → ℝ} {a b : ℝ}
    (ht : Iterated (fun x y ↦ h (S.rho x y)) X Y atTop atTop u v a b) : b ≤ a := by
  obtain ⟨hu, ha, hv, hb⟩ := ht
  by_contra! hab
  obtain ⟨p, hap, hpb⟩ := exists_between hab
  obtain ⟨q, hpq, hqb⟩ := exists_between hpb
  have hl : ∀ᶠ j in atTop, ∀ᶠ i in atTop, h (S.rho (X i) (Y j)) < p := by
    filter_upwards [ha.eventually_lt_const hap] with j hj
    exact (hu j).eventually_lt_const hj
  have hh : ∀ᶠ i in atTop, ∀ᶠ j in atTop, q < h (S.rho (X i) (Y j)) := by
    filter_upwards [hb.eventually_const_lt hqb] with i hi
    exact (hv i).eventually_const_lt hi
  obtain ⟨j₀, hj₀⟩ := hl.exists
  obtain ⟨i₀, hi₀⟩ := hj₀.exists
  obtain ⟨i₁, hi₁⟩ := hh.exists
  obtain ⟨j₁, hj₁⟩ := hi₁.exists
  have hmid := intermediate_value_univ (S.rho (X i₀) (Y j₀)) (S.rho (X i₁) (Y j₁)) hc
  obtain ⟨s, hs⟩ := hmid (show p ∈ _ from ⟨hi₀.le, (hpq.trans hj₁).le⟩)
  obtain ⟨t, ht⟩ := hmid (show q ∈ _ from ⟨(hi₀.trans hpq).le, hj₁.le⟩)
  have hst : s < t := hm.reflect_lt (by rwa [hs, ht])
  have hs' : ∀ᶠ j in atTop, ∀ᶠ i in atTop, S.rho (X i) (Y j) < s :=
    hl.mono (fun _ hj ↦ hj.mono (fun _ hi ↦ hm.reflect_lt (hi.trans_eq hs.symm)))
  obtain ⟨hX, hY⟩ := S.bounded_of_low hs'
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hsU : ∀ᶠ j in U, ∀ᶠ i in U, S.rho (X i) (Y j) < s :=
    (hs'.filter_mono hU).mono (fun _ hj ↦ hj.filter_mono hU)
  have htU := S.exchange hr hX hY hsU (show 0 < t - s by linarith)
  obtain ⟨i, hi, hi'⟩ := (htU.and (hh.filter_mono hU)).exists
  obtain ⟨j, hj, hj'⟩ := (hi.and (hi'.filter_mono hU)).exists
  have hle : S.rho (X i) (Y j) ≤ t := by linarith
  exact hj'.not_ge ((hm hle).trans_eq ht)

theorem stable_transform (hr : ReflexiveSpace E) {h : ℝ → ℝ} (hm : Monotone h)
    (hc : Continuous h) : Stable (fun x y ↦ h (S.rho x y)) := by
  intro X Y u v a b ht
  refine le_antisymm ?_ (S.transform_bound hr hm hc ht)
  apply S.transform_bound hr hm hc (X := Y) (Y := X) (u := v) (v := u)
  obtain ⟨hu, ha, hv, hb⟩ := ht
  refine ⟨fun i ↦ ?_, hb, fun j ↦ ?_, ha⟩
  · simpa only [S.comm (X i)] using hv i
  · simpa only [S.comm _ (Y j)] using hu j

end System

/-- Conditions on an upper control. Only its nonnegative half is used as
a distance transform, and it may be extended constantly by zero to the left. -/
structure Gauge (h : ℝ → ℝ) : Prop where
  mono : Monotone h
  cont : Continuous h
  zero : h 0 = 0
  pos : ∀ t, 0 < t → 0 < h t
  subadd : ∀ x y, 0 ≤ x → 0 ≤ y → h (x + y) ≤ h x + h y

variable {h : ℝ → ℝ}

theorem System.rho_nonneg (S : System E) (x y : E) : 0 ≤ S.rho x y :=
  (div_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).trans (S.lower x y)

def System.transformed (S : System E) (g : Gauge h) : MetricSpace E where
  dist x y := h (S.rho x y)
  dist_self x := by rw [S.self, g.zero]
  dist_comm x y := by rw [S.comm]
  dist_triangle x y z := (g.mono (S.triangle x y z)).trans
    (g.subadd _ _ (S.rho_nonneg x y) (S.rho_nonneg y z))
  eq_of_dist_eq_zero := by
    intro x y he
    apply S.sep
    exact le_antisymm (le_of_not_gt (fun ht ↦ (g.pos _ ht).ne he.symm)) (S.rho_nonneg x y)

theorem gauge_upper [SeparableSpace E] (g : Gauge h) (lo : ℝ → ℝ)
    (ht : ∀ t : ℝ, 0 ≤ t → lo (3*t) ≤ h t) (hr : ReflexiveSpace E) :
    ∃ m : MetricSpace E, Stable (distance m) ∧
      ∀ x y : E, lo ‖x-y‖ ≤ distance m x y ∧ distance m x y ≤ h ‖x-y‖ := by
  obtain ⟨S⟩ := exists_system hr
  refine ⟨S.transformed g, S.stable_transform hr g.mono g.cont, fun x y ↦ ?_⟩
  have hl := ht (‖x-y‖/3) (by positivity)
  rw [show 3 * (‖x-y‖ / 3) = ‖x-y‖ by ring] at hl
  exact ⟨hl.trans (g.mono (S.lower x y)), g.mono (S.upper x y)⟩

/-- A lower control is universally achievable with the prescribed
upper control exactly when it passes the three-to-one scale test.
It suffices to test a single separable reflexive space. -/
theorem optimal_controls (g : Gauge h) (lo : ℝ → ℝ) :
    (∀ t : ℝ, 0 ≤ t → lo (3*t) ≤ h t) ↔
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [SeparableSpace F],
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F) →
        ∃ m : MetricSpace F, Stable (distance m) ∧
          ∀ x y : F, lo ‖x-y‖ ≤ distance m x y ∧ distance m x y ≤ h ‖x-y‖ := by
  constructor
  · intro ht F _ _ _ hr
    exact gauge_upper g lo ht hr
  · intro hf t ht
    haveI := Sharp.sep
    obtain ⟨m, hs, hd⟩ := hf Sharp.Space Sharp.refl
    exact Sharp.controls hs id lo h hd ht

end Kalton
