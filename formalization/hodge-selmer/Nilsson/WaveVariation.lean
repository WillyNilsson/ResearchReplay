module

public import Nilsson.WaveBoundary
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Continuity and persistence of positivity on varying kernels. We use
compactness of a fixed unit sphere, with no restriction on the topology
of the parameter space beyond preconnectedness for the final propagation. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap Filter Topology

theorem positive_of_nonnegative {V : Type*} [AddCommGroup V] [Module ℝ V]
    {q : Pairing V} {U : Submodule ℝ V}
    (sym : ∀ x ∈ U, ∀ y ∈ U, q x y = q y x)
    (sep : TestsAll q U U)
    (hn : ∀ x ∈ U, 0 ≤ q x x) : Positive q U := by
  refine ⟨sym,fun x hx ne => (hn x hx).lt_of_ne ?_⟩
  intro eq
  apply ne
  apply sep _ hx
  intro y hy
  by_contra e
  let t := -(q y y + 1)/(2 * q x y)
  have he : q (y + t • x) (y + t • x) = -1 := by
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      ← eq,sym _ hy _ hx]
    unfold t
    field_simp
    ring
  have hh := hn _ (U.add_mem hy (U.smul_mem t hx))
  rw [he] at hh
  exact (neg_lt_zero.mpr zero_lt_one).not_ge hh

section Variation
variable {T V : Type*} [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
lemma unit_mem (U : Submodule ℝ V) {x : V} (hx : x ∈ U) (hne : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0:V) 1 ∩ (U : Set V) := by
  refine ⟨?_,U.smul_mem _ hx⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

lemma unit_compact (U : Submodule ℝ V) :
    IsCompact (Metric.sphere (0:V) 1 ∩ (U : Set V)) :=
  (isCompact_sphere _ _).inter_right U.isClosed_of_finiteDimensional

/-- A family of solutions of Lₜvₜ = bₜ tends to zero if bₜ tends to zero
and the central L is injective on the prescribed fixed solution subspace. -/
theorem tendsto_solution (U : Submodule ℝ V) (L : T → End ℝ V)
    (hc : Continuous (fun p : T × V => L p.1 p.2)) (s : T)
    (hi : ∀ x ∈ U, L s x = 0 → x = 0) (v : T → V) (hv : ∀ t, v t ∈ U)
    (h0 : Tendsto (fun t => L t (v t)) (𝓝 s) (𝓝 0)) :
    Tendsto v (𝓝 s) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hh : ∀ᶠ t in 𝓝 s, ∀ x ∈ Metric.sphere (0:V) 1 ∩ (U : Set V),
      ‖L t (v t)‖ < ε * ‖L t x‖ := by
    apply (unit_compact U).eventually_forall_of_forall_eventually
    intro x hx
    have ne : L s x ≠ 0 := by
      intro e
      have hh := hx.1
      simp [hi _ hx.2 e] at hh
    exact ((h0.comp (continuous_fst.tendsto (s,x))).norm).eventually_lt
      (tendsto_const_nhds.mul (hc.norm.tendsto (s,x)))
      (by rw [norm_zero]; exact mul_pos he (norm_pos_iff.mpr ne))
  filter_upwards [hh] with t ht
  rw [dist_zero_right]
  by_cases e : v t = 0
  · rwa [e,norm_zero]
  have h := ht _ (unit_mem U (hv t) e)
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    ← mul_assoc,← div_eq_mul_inv] at h
  have hL : 0 < ‖L t (v t)‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro eq
    rw [← eq,mul_zero] at h
    exact lt_irrefl _ h
  have hd : 1 < ε / ‖v t‖ := lt_of_mul_lt_mul_right (by rwa [one_mul]) hL.le
  simpa using (lt_div_iff₀ (norm_pos_iff.mpr e)).mp hd

variable (U : Submodule ℝ V) (L : T → End ℝ V) (q : T → Pairing V)

def goodSet : Set T := {t | Positive (q t) (U ⊓ ker (L t))}

theorem open_positive (hc : Continuous (fun p : T × V => L p.1 p.2))
    (hq : Continuous (fun p : T × V => q p.1 p.2 p.2))
    (sym : ∀ t, ∀ x ∈ U ⊓ ker (L t), ∀ y ∈ U ⊓ ker (L t), q t x y = q t y x) :
    IsOpen (goodSet U L q) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have hh : ∀ᶠ s in 𝓝 t, ∀ x ∈ Metric.sphere (0:V) 1 ∩ (U : Set V),
      L s x ≠ 0 ∨ 0 < q s x x := by
    apply (unit_compact U).eventually_forall_of_forall_eventually
    intro x hx
    by_cases e : L t x = 0
    · have ne : x ≠ 0 := by
        intro he
        have h := hx.1
        simp [he] at h
      have p := (show Positive (q t) (U ⊓ ker (L t)) from ht).pos x ⟨hx.2,mem_ker.mpr e⟩ ne
      exact (continuousAt_const.eventually_lt (hq.continuousAt (x := (t,x))) p).mono
        (fun _ h => Or.inr h)
    exact ((hc.continuousAt (x := (t,x))).eventually_ne e).mono (fun _ h => Or.inl h)
  filter_upwards [hh] with s h
  refine ⟨sym s,?_⟩
  intro x hx ne
  have hv := (h _ (unit_mem U hx.1 ne)).resolve_left (by rw [map_smul,mem_ker.mp hx.2,smul_zero]; simp)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hv
  have hnn := inv_nonneg.mpr (norm_nonneg x)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hv hnn) hnn

omit [FiniteDimensional ℝ V] in
theorem closed_positive (hq : Continuous (fun p : T × V => q p.1 p.2 p.2))
    (sym : ∀ t, ∀ x ∈ U ⊓ ker (L t), ∀ y ∈ U ⊓ ker (L t), q t x y = q t y x)
    (sep : ∀ t, TestsAll (q t) (U ⊓ ker (L t)) (U ⊓ ker (L t)))
    (approx : ∀ t, ∀ x ∈ U ⊓ ker (L t), ∃ v : T → V,
      (∀ s, v s ∈ U ⊓ ker (L s)) ∧ Tendsto v (𝓝 t) (𝓝 x)) :
    IsClosed (goodSet U L q) := by
  apply isClosed_of_closure_subset
  intro t ht
  apply positive_of_nonnegative (sym t) (sep t)
  intro x hx
  obtain ⟨v,hv,he⟩ := approx t x hx
  by_contra! h
  have hh : ∀ᶠ s in 𝓝 t, q s (v s) (v s) < 0 :=
    ((hq.tendsto (t,x)).comp (tendsto_id.prodMk_nhds he)).eventually_lt tendsto_const_nhds h
  obtain ⟨s,hs,neg⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually hh).exists
  exact neg.not_ge ((show Positive (q s) (U ⊓ ker (L s)) from hs).nonneg _ (hv s))

theorem propagate [PreconnectedSpace T] (hc : Continuous (fun p : T × V => L p.1 p.2))
    (hq : Continuous (fun p : T × V => q p.1 p.2 p.2))
    (sym : ∀ t, ∀ x ∈ U ⊓ ker (L t), ∀ y ∈ U ⊓ ker (L t), q t x y = q t y x)
    (sep : ∀ t, TestsAll (q t) (U ⊓ ker (L t)) (U ⊓ ker (L t)))
    (approx : ∀ t, ∀ x ∈ U ⊓ ker (L t), ∃ v : T → V,
      (∀ s, v s ∈ U ⊓ ker (L s)) ∧ Tendsto v (𝓝 t) (𝓝 x))
    (s : T) (hs : Positive (q s) (U ⊓ ker (L s))) :
    ∀ t, Positive (q t) (U ⊓ ker (L t)) := by
  have cl : IsClopen (goodSet U L q) :=
    ⟨closed_positive U L q hq sym sep approx,open_positive U L q hc hq sym⟩
  intro t
  change t ∈ goodSet U L q
  rw [cl.eq_univ ⟨s,hs⟩]
  exact Set.mem_univ _

end Variation
end Nilsson.Wave
