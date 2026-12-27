import Kalton.WeakBlocks
import Kalton.Commutation

/-!
# Profiles of bounded families

The scalar field records distances to each fixed point. Its supporting
functionals are weak-star limits of norming functionals. We use these to
obtain the lower semicontinuity required at a varying minimizer.
-/

noncomputable section
open Set Filter Topology
namespace Kalton

structure Profile (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  F : E → ℝ
  nonneg : ∀ z, 0 ≤ F z
  short : ∀ u v, F u ≤ F v + ‖u-v‖
  proper : ∀ u, ‖u‖ ≤ F u + F 0
  tangent : ∀ u, ∃ f : Ball E, ∀ v, F u + ev f (u-v) ≤ F v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} {U : Ultrafilter J} {X Y : J → E} {x y : E}

namespace Profile

def pt (x : E) : Profile E where
  x := x
  F := fun z ↦ ‖x - z‖
  nonneg _ := norm_nonneg _
  short u v := by rw [norm_sub_rev u v]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  proper u := by
    rw [sub_zero,norm_sub_rev x u]
    exact norm_le_norm_sub_add _ _
  tangent u := by
    obtain ⟨f,h⟩ := norming (x-u)
    refine ⟨f,fun v ↦ ?_⟩
    rw [← h, ← map_add, sub_add_sub_cancel]
    exact (le_abs_self _).trans (ev_le f _)

@[simp] theorem pt_zero (x : E) : (pt x).F 0 = ‖x‖ := by change ‖x - 0‖ = _; rw [sub_zero]

structure Approaches (U : Ultrafilter J) (X : J → E) (P : Profile E) : Prop where
  bounded : NormBounded X
  weak : Weakly U X P.x
  value : ∀ u, Tendsto (fun i ↦ ‖X i - u‖) U (𝓝 (P.F u))

theorem exists_profile (hr : ReflexiveSpace E) (hb : NormBounded X) (U : Ultrafilter J) :
    ∃ P : Profile E, Approaches U X P := by
  obtain ⟨x,hx⟩ := weakly_exists hr hb U
  have hh (u : E) : ∃ t, 0 ≤ t ∧ Tendsto (fun i ↦ ‖X i - u‖) U (𝓝 t) := by
    obtain ⟨M,_,hM⟩ := hb
    obtain ⟨t,ht,ht'⟩ := bounded_limit U (g := fun i ↦ ‖X i - u‖) (M := M + ‖u‖)
      (fun i ↦ ⟨norm_nonneg _,(norm_sub_le _ _).trans (add_le_add_left (hM i) _)⟩)
    exact ⟨t,ht.1,ht'⟩
  choose F hF tF using hh
  refine ⟨⟨x,F,hF,?_,?_,?_⟩,hb,hx,tF⟩
  · intro u v
    exact le_of_tendsto_of_tendsto' (tF u) ((tF v).add_const _) (fun i ↦ (pt (X i)).short _ _)
  · intro u
    exact ge_of_tendsto ((tF u).add (tF 0)) (Eventually.of_forall fun i ↦ (pt (X i)).proper u)
  · intro u
    choose f hf using fun i ↦ (pt (X i)).tangent u
    obtain ⟨g,hg⟩ := compact_limit U f
    refine ⟨g,fun v ↦ ?_⟩
    have he := ((continuous_ev (u-v)).tendsto _).comp hg
    exact le_of_tendsto_of_tendsto' ((tF u).add he) (tF v) (fun i ↦ hf i v)

theorem lsc (P : Profile E) (h : Weakly U Y y) {r : ℝ} (hh : ∀ᶠ i in U, P.F (Y i) ≤ r) :
    P.F y ≤ r := by
  obtain ⟨f,hf⟩ := P.tangent y
  have ht := ((h (ev f)).const_sub (ev f y)).const_add (P.F y)
  rw [sub_self,add_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [hh] with i hi
  rw [← map_sub]
  exact (hf _).trans hi

theorem varying {P : J → Profile E} {Q : Profile E}
    (h : ∀ w, Tendsto (fun i ↦ (P i).F w) U (𝓝 (Q.F w))) (hy : Tendsto Y U (𝓝 y)) :
    Tendsto (fun i ↦ (P i).F (Y i)) U (𝓝 (Q.F y)) := by
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp hy
  have hl := (h y).sub ht
  have hu := (h y).add ht
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro i
    have h' := (P i).short y (Y i)
    rw [norm_sub_rev] at h'
    exact sub_le_iff_le_add.mpr h'
  · exact fun i ↦ (P i).short _ _

end Profile
end Kalton
