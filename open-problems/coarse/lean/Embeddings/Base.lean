import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stability of the ordinary ℓ¹ distance

No separability assumption on the coordinate set is needed. A bounded family
has a coordinatewise ultralimit in ℓ¹. Its asymptotic distance to every fixed
point is a fixed offset plus the distance from that limit.
-/
noncomputable section
open Filter Topology Set
open scoped ENNReal
namespace Coarse

abbrev One (I : Type*) := lp (fun _ : I => ℝ) 1

variable {I S : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]

lemma sum_norm (x : lp E 1) : HasSum (fun i => ‖x i‖) ‖x‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    lp.hasSum_norm (p := 1) (by simp) x

lemma sum_norm_sub (x y : lp E 1) :
    HasSum (fun i => ‖x i - y i‖) ‖x - y‖ :=
  sum_norm (x - y)

lemma coord_le (x : lp E 1) (i : I) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp) x i

lemma bounded_limit (U : Ultrafilter S) {f : S → ℝ} {M : ℝ}
    (h : ∀ i, |f i| ≤ M) : ∃ t, Tendsto f U (𝓝 t) := by
  obtain ⟨t, _, ht⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds
    (U.map f) (le_principal_iff.mpr (show _ ∈ Filter.map f (U : Filter S)
      from Filter.mem_map.mpr (mem_of_superset univ_mem (fun i _ => abs_le.mp (h i)))))
  exact ⟨t, ht⟩

lemma one_limit (U : Ultrafilter S) {f : S → One I} {M : ℝ}
    (h : ∀ i, ‖f i‖ ≤ M) :
    ∃ (z : One I) (r : ℝ), ∀ y : One I,
      Tendsto (fun i => ‖f i - y‖) U (𝓝 (r + ‖z - y‖)) := by
  choose v hv using fun a : I =>
    bounded_limit U (f := fun i => f i a) (M := M)
      (fun i => (Real.norm_eq_abs _ ▸ coord_le (f i) a).trans (h i))
  have hb : Bornology.IsBounded (range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨i,rfl⟩; exact h i⟩
  let z : One I := ⟨v, lp.memℓp_of_tendsto hb
    (l := (U : Filter S)) (tendsto_pi_nhds.mpr hv)⟩
  obtain ⟨r, hr⟩ := bounded_limit U (f := fun i => ‖f i - z‖) (M := M + ‖z‖)
    (fun i => by rw [abs_of_nonneg (norm_nonneg _)]; exact
      (norm_sub_le _ _).trans (add_le_add_left (h i) _))
  refine ⟨z, r, fun y => ?_⟩
  have hd := tendsto_tsum_of_dominated_convergence (𝓕 := (U : Filter S))
    (f := fun i a => ‖f i a - y a‖ - ‖f i a - z a‖)
    (g := fun a => ‖z a - y a‖) (sum_norm_sub z y).summable
  have ha (a : I) : Tendsto (fun i => ‖f i a - y a‖ - ‖f i a - z a‖)
      U (𝓝 ‖z a - y a‖) := by
    have hz : Tendsto (fun i => f i a) U (𝓝 (z a)) := hv a
    simpa only [sub_self, norm_zero, sub_zero] using
      (hz.sub_const (y a)).norm.sub (hz.sub_const (z a)).norm
  have he (i : S) (a : I) :
      ‖‖f i a - y a‖ - ‖f i a - z a‖‖ ≤ ‖z a - y a‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [sub_sub_sub_cancel_left])
  have ht := hd ha (Eventually.of_forall he)
  rw [(sum_norm_sub z y).tsum_eq] at ht
  apply (hr.add ht).congr'
  exact Eventually.of_forall fun i => by
    change ‖f i - z‖ + (∑' a, (‖f i a - y a‖ - ‖f i a - z a‖)) = ‖f i - y‖
    rw [((sum_norm_sub (f i) y).sub (sum_norm_sub (f i) z)).tsum_eq]
    linarith

/-- A strict margin makes it possible to exchange ultrafilters without
losing a weak inequality at the boundary. -/
def Far {Y : Type*} [NormedAddCommGroup Y] (f : S → Y) (ε : ℝ)
    (U V : Ultrafilter S) : Prop :=
  ∃ r > ε, ∀ᶠ i in U, ∀ᶠ j in V, r ≤ ‖f i - f j‖

lemma one_far_swap {f : S → One I} {M : ℝ} (h : ∀ i, ‖f i‖ ≤ M)
    {ε : ℝ} {U V : Ultrafilter S} (hf : Far f ε U V) : Far f ε V U := by
  obtain ⟨x, a, hx⟩ := one_limit U h
  obtain ⟨y, b, hy⟩ := one_limit V h
  obtain ⟨r, hr, hfar⟩ := hf
  have hr' : r ≤ b + (a + ‖x - y‖) := by
    apply ge_of_tendsto ((hx y).const_add b)
    filter_upwards [hfar] with i hi
    rw [norm_sub_rev]
    exact ge_of_tendsto (hy (f i)) (hi.mono fun j hj => by rw [norm_sub_rev]; exact hj)
  obtain ⟨s, hs, hs'⟩ := exists_between hr
  refine ⟨s, hs, ?_⟩
  have hs'' : s < a + (b + ‖y - x‖) := by rw [norm_sub_rev]; linarith
  filter_upwards [((hy x).const_add a).eventually (lt_mem_nhds hs'')] with j hj
  apply Eventually.mono ((hx (f j)).eventually (lt_mem_nhds ?_))
  · intro i hi
    rw [norm_sub_rev]
    exact le_of_lt hi
  · rw [norm_sub_rev]
    exact hj

end Coarse
