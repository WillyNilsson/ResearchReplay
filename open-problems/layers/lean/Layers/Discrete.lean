import Kalton.Main

/-!
The discrete metric, with its exact stability assertion.
-/
noncomputable section
open Set Filter Topology
namespace Layers

variable {I : Type*} [DecidableEq I]

def flat (x y : I) : ℝ := if x = y then 0 else 1

theorem flat_comm (x y : I) : flat x y = flat y x := by simp [flat, eq_comm]

def discrete (I : Type*) [DecidableEq I] : MetricSpace I where
  dist := flat
  dist_self x := by simp [flat]
  dist_comm := flat_comm
  dist_triangle x y z := by
    unfold flat
    split_ifs <;> first | norm_num; done | grind
  eq_of_dist_eq_zero := by simp [flat]

variable {U V : Ultrafilter ℕ} {u : ℕ → ℝ} {a : ℝ} {X Y : ℕ → I}

def At (X : ℕ → I) (U : Ultrafilter ℕ) (x : I) : Prop := ∀ᶠ i in U, X i = x

theorem flat_outer
    (hi : ∀ j, Tendsto (fun i => flat (X i) (Y j)) U (𝓝 (u j)))
    (ho : Tendsto u V (𝓝 a)) (ha : a ≠ 1) :
    ∃ z, At X U z ∧ At Y V z := by
  have hh : ∀ᶠ j in V, At X U (Y j) := by
    filter_upwards [ho.eventually (isOpen_ne.mem_nhds ha)] with j hj
    have hu : u j ≠ 1 := hj
    filter_upwards [(hi j).eventually (isOpen_ne.mem_nhds hu)] with i hi'
    have h : flat (X i) (Y j) ≠ 1 := hi'
    by_contra hn
    simp [flat, hn] at h
  obtain ⟨j,hj⟩ := hh.exists
  refine ⟨Y j,hj,?_⟩
  filter_upwards [hh] with k hk
  obtain ⟨i,hi,hk'⟩ := (hk.and hj).exists
  exact hi.symm.trans hk'

theorem flat_zero (hi : ∀ j, Tendsto (fun i => flat (X i) (Y j)) U (𝓝 (u j)))
    (ho : Tendsto u V (𝓝 a)) {z : I} (hx : At X U z) (hy : At Y V z) : a = 0 := by
  apply tendsto_nhds_unique ho
  apply tendsto_const_nhds.congr'
  filter_upwards [hy] with j hj
  apply Eq.symm
  apply tendsto_nhds_unique (hi j)
  apply tendsto_const_nhds.congr'
  filter_upwards [hx] with i hi'
  simp [hi', hj, flat]

theorem flat_stable : Kalton.StableU (flat : I → I → ℝ) := by
  intro X Y _ U V u v a b h
  obtain ⟨hi,ho,gi,go⟩ := h
  have gj (i) : Tendsto (fun j => flat (Y j) (X i)) V (𝓝 (v i)) := by
    simpa only [flat_comm _ (X i)] using gi i
  by_cases ha : a = 1
  · by_cases hb : b = 1
    · exact ha.trans hb.symm
    obtain ⟨_,hy,hx⟩ := flat_outer gj go hb
    exact (flat_zero hi ho hx hy).trans (flat_zero gj go hy hx).symm
  obtain ⟨_,hx,hy⟩ := flat_outer hi ho ha
  exact (flat_zero hi ho hx hy).trans (flat_zero gj go hy hx).symm

end Layers
