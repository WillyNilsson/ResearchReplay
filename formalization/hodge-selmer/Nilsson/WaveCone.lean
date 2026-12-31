module

public import Nilsson.WavePerfect
public import Nilsson.WaveVariation
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Continuity of the primitive spaces and propagation of joint
Hodge–Riemann for the second member of a Lefschetz pair. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap Filter Topology
variable {T V : Type*} [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Cone (T : Type*) [TopologicalSpace T] (X : Axis V) (ψ : Pairing V) where
  Y : T → Axis V
  G : ℤ → Submodule ℝ V
  fixed : ∀ t, (Y t).G = G
  across : ∀ t, Along X (Y t)
  along : ∀ t, Along (Y t) X
  compatible : ∀ t, Compatible (Y t) ψ
  vary : Continuous (fun p : T × V => (Y p.1).E p.2)

variable {X : Axis V} {ψ : Pairing V}
namespace Cone
variable (c : Cone T X ψ)

def base (m n : ℕ) := X.prim m ⊓ c.G n
def cut (n : ℕ) (t : T) := (c.Y t).E^(n+1)
def form (m n : ℕ) (t : T) := twist X (c.Y t) ψ m n

theorem prim (m n : ℕ) (t : T) :
    c.base m n ⊓ ker (c.cut n t) = X.prim m ⊓ (c.Y t).prim n := by
  rw [base,inf_assoc,← c.fixed t]
  rfl

theorem continuous_power (n : ℕ) :
    Continuous (fun p : T × V => ((c.Y p.1).E ^ n) p.2) := by
  induction n with
  | zero => simpa using (continuous_snd : Continuous (Prod.snd : T × V → V))
  | succ n ih =>
    simp_rw [step_pow]
    exact c.vary.comp (continuous_fst.prodMk ih)

theorem lift (m n : ℕ) (x : V) (hx : x ∈ c.base m n) (s : T) :
    ∃ z ∈ c.base m (n+2), ((c.Y s).E^(n+2)) z = c.cut n s x := by
  have he : x ∈ (c.Y s).G n := by rw [c.fixed]; exact hx.2
  have hh := (c.Y s).grade_pow he (n+1)
  rw [show (n:ℤ)-2*↑(n+1:ℕ) = -↑(n+2:ℕ) by omega] at hh
  have h := (c.along s).prim_stable (c.across s) m
  obtain ⟨z,hz,hk,e⟩ := h.up (n+2) _ (h.down_pow hx.1 _) hh
  rw [c.fixed] at hk
  exact ⟨z,⟨hz,hk⟩,e⟩

theorem corrected (m n : ℕ) (s : T) {x z : V} (hx : x ∈ c.base m n)
    (hz : z ∈ c.base m (n+2)) (he : ((c.Y s).E^(n+2)) z = c.cut n s x) :
    x - (c.Y s).E z ∈ c.base m n ⊓ ker (c.cut n s) := by
  have h := (c.along s).prim_stable (c.across s) m
  have hh := (c.Y s).lower _ z (show z ∈ (c.Y s).G (↑(n+2:ℕ)) by rw [c.fixed]; exact hz.2)
  rw [show (↑(n+2:ℕ):ℤ)-2 = n by omega,c.fixed] at hh
  refine ⟨(c.base m n).sub_mem hx ⟨h.down _ hz.1,hh⟩,mem_ker.mpr ?_⟩
  rw [map_sub,← he,cut,advance,sub_self]

variable [FiniteDimensional ℝ V]

theorem continuous_form (m n : ℕ) :
    Continuous (fun p : T × V => c.form m n p.1 p.2 p.2) := by
  let f : V →ₗ[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ψ
  have hf : Continuous (fun p : T × V => f p.2) := f.continuous_of_finiteDimensional.comp continuous_snd
  exact hf.clm_apply ((X.E^m).continuous_of_finiteDimensional.comp (c.continuous_power n))

theorem approximate (m n : ℕ) (t : T) (x : V) (hx : x ∈ c.base m n ⊓ ker (c.cut n t)) :
    ∃ v : T → V, (∀ s, v s ∈ c.base m n ⊓ ker (c.cut n s)) ∧
      Tendsto v (𝓝 t) (𝓝 x) := by
  choose z hz he using c.lift m n x hx.1
  have hv : Tendsto z (𝓝 t) (𝓝 0) := by
    refine tendsto_solution _ (fun s => (c.Y s).E^(n+2)) (c.continuous_power (n+2)) t ?_ z hz ?_
    · intro u hu eq
      apply ((c.Y t).hard (n+2)).injOn (show u ∈ (c.Y t).G (↑(n+2:ℕ))
        by rw [c.fixed]; exact hu.2) (zero_mem _)
      rwa [map_zero]
    · simp_rw [he]
      have h : Continuous (fun s => c.cut n s x) :=
        (c.continuous_power _).comp (continuous_id.prodMk continuous_const)
      simpa only [mem_ker.mp hx.2] using h.tendsto t
  refine ⟨fun s => x - (c.Y s).E (z s),fun s => c.corrected m n s hx.1 (hz s) (he s),?_⟩
  have hd : Tendsto (fun s => (c.Y s).E (z s)) (𝓝 t) (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,map_zero] using
      (c.vary.tendsto (t,0)).comp (tendsto_id.prodMk_nhds hv)
  simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hd

/-- Primitive positivity propagates through the entire parameter space,
including boundary parameters where the hard Lefschetz maps remain bijective. -/
theorem propagate [PreconnectedSpace T] (hx : Compatible X ψ) (hs : Separates ψ)
    (s : T) (hp : Polarized X (c.Y s) ψ) : ∀ t, Polarized X (c.Y t) ψ := by
  intro t m n
  have sg := (c.across s).graded_sign (c.along s) hx (c.compatible s) hs hp
  rw [c.fixed] at sg
  rw [← c.prim]
  refine Wave.propagate (c.base m n) (c.cut n) (c.form m n) (c.continuous_power _) (c.continuous_form _ _)
    ?_ ?_ (c.approximate m n) s ?_ t
  · intro u x hxm y _
    have sg' : GradedSign X (c.Y u).G ψ := by rwa [c.fixed]
    have hn : x ∈ (c.Y u).G n := by rw [c.fixed]; exact hxm.1.2
    exact (c.across u).twist_symm hx (c.compatible u) sg' _ _ x hxm.1.1.1 hn y
  · intro u
    rw [c.prim]
    exact (c.across u).primitive_dual (c.along u) hx (c.compatible u) hs _ _
  rw [c.prim]
  exact hp _ _

end Cone
end Nilsson.Wave
