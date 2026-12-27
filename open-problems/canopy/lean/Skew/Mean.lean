import Skew.Imports

/-!
A mean on bounded functions invariant on the left-uniformly continuous subspace.
A sequence which conjugates every fixed group element to the identity suffices.
-/

namespace Skew
noncomputable section
open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]

def Bounded (f : G → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C

def LeftUniform (f : G → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 (1 : G), ∀ x : G, |f (x * u) - f x| < ε

def SkewAmenable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ M : (G → ℝ) → ℝ,
    (∀ a, M (fun _ => a) = a) ∧
    (∀ f : G → ℝ, Bounded f → (∀ x, 0 ≤ f x) → 0 ≤ M f) ∧
    (∀ f h : G → ℝ, Bounded f → Bounded h →
      M (fun x => f x + h x) = M f + M h) ∧
    (∀ (a : ℝ) (f : G → ℝ), Bounded f → M (fun x => a * f x) = a * M f) ∧
    (∀ (g : G) (f : G → ℝ), Bounded f → LeftUniform f → M (fun x => f (g * x)) = M f)

private def U : Ultrafilter ℕ := Ultrafilter.of atTop

private def M (p : ℕ → G) (f : G → ℝ) :=
  limUnder (↑U : Filter ℕ) (fun n => f (p n))


omit [Group G] [TopologicalSpace G] in
private lemma tends (p : ℕ → G) {f : G → ℝ} (hf : Bounded f) :
    Tendsto (fun n => f (p n)) (↑U : Filter ℕ) (𝓝 (M p f)) := by
  obtain ⟨C,hC⟩ := hf
  let V := Ultrafilter.map (fun n => f (p n)) U
  have hV : (↑V : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    apply Filter.le_principal_iff.mpr
    exact Filter.mem_map.mpr (Filter.Eventually.of_forall fun n => abs_le.mp (hC (p n)))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds V hV
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem skew_of_conjugate (p : ℕ → G)
    (hp : ∀ g : G, Tendsto (fun n => (p n)⁻¹ * g * p n) atTop (𝓝 1)) :
    SkewAmenable G := by
  refine ⟨M p, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact Tendsto.limUnder_eq tendsto_const_nhds
  · intro f hf hpos
    exact ge_of_tendsto (tends p hf) (Eventually.of_forall fun n => hpos (p n))
  · intro f h hf hh
    exact ((tends p hf).add (tends p hh)).limUnder_eq
  · intro a f hf
    exact ((tends p hf).const_mul a).limUnder_eq
  · intro g f hf hu
    have ht : Tendsto (fun n => f (g * p n) - f (p n)) (↑U : Filter ℕ) (𝓝 0) := by
      apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(hp g).eventually (hu ε hε)] with n hn
      simpa only [Real.dist_eq, sub_zero, ← mul_assoc, mul_inv_cancel, one_mul] using hn (p n)
    have h := ht.add (tends p hf)
    simp only [sub_add_cancel, zero_add] at h
    exact h.limUnder_eq

end
end Skew
