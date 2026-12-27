import Kalton.Restriction

/-!
# A better constant for two samples from the same law

Uniform distortion three controls every pair. When the two samples
have identical marginal ultrafilters we can use the same level and
the same center. Subtracting the two inequalities costs only two.
-/
noncomputable section
open Set Filter NormedSpace TopologicalSpace
namespace Kalton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Level.One.diameter {L : Level (Ball E)} {x y z : E} {r : ℝ}
    (hx : L.One x z r) (hy : L.One y z r) : ‖x - y‖ ≤ 2*r := by
  obtain ⟨f,hf⟩ := norming_sub x y
  obtain ⟨c,hc,hfc⟩ := L.cover f
  linarith [(abs_le.mp (hx c hc f hfc)).2,(abs_le.mp (hy c hc f hfc)).1]

theorem System.diagonal (S : System E) (hr : ReflexiveSpace E)
    {I : Type*} {X : I → E} (hb : NormBounded X) (U : Ultrafilter I) {r s : ℝ}
    (h : ∀ᶠ i in U, ∀ᶠ j in U, S.rho (X i) (X j) < r) (hs : 2*r < s) :
    ∀ᶠ i in U, ∀ᶠ j in U, ‖X i - X j‖ < s := by
  obtain ⟨x,hx⟩ := exists_weakLim hr hb U
  let e := (s-2*r)/12
  have he : 0 < e := by unfold e; linarith
  have hh : ∀ᶠ i in U, ∀ᶠ j in U, S.rho (X j) (X i) < r :=
    h.mono fun i hi ↦ hi.mono fun j hj ↦ (S.comm _ _).trans_lt hj
  obtain ⟨n, hn, _⟩ := S.second hx hb he (hh.mono fun _ hi ↦ S.first hx hi he)
  filter_upwards [hn] with i hi
  filter_upwards [hn] with j hj
  exact (hi.diameter hj).trans_lt (by unfold e; linarith)

theorem diagonal_restriction (hr : ReflexiveSpace E) {I : Type*} [Countable I]
    (f : I → E) (hb : NormBounded f) :
    ∃ D : I → I → ℝ, StableU D ∧ (∀ i j, D i j = D j i) ∧
      (∀ i j, ‖f i - f j‖ / 3 ≤ D i j ∧ D i j ≤ ‖f i - f j‖) ∧
      ∀ (U : Ultrafilter I) (r s : ℝ),
        (∀ᶠ i in U, ∀ᶠ j in U, D i j < r) → 2*r < s →
          ∀ᶠ i in U, ∀ᶠ j in U, dist (f i) (f j) < s := by
  let P := Submodule.span ℝ (Set.range f)
  let Q := P.topologicalClosure
  have hs : IsSeparable (P : Set E) := (Set.countable_range f).isSeparable.span
  have hQ : IsSeparable (Q : Set E) := hs.closure
  letI : SeparableSpace (↥Q) := hQ.separableSpace
  let g : I → Q := fun i ↦ ⟨f i, P.le_topologicalClosure (Submodule.subset_span
    (show f i ∈ Set.range f from ⟨i,rfl⟩))⟩
  have ht := closed_subspace hr Q P.isClosed_topologicalClosure
  obtain ⟨S⟩ := exists_system ht
  refine ⟨fun i j ↦ S.rho (g i) (g j), ?_, fun _ _ ↦ S.comm _ _,
    fun i j ↦ ⟨S.lower (g i) (g j),S.upper (g i) (g j)⟩, ?_⟩
  · intro X Y hU U V u v a b h
    exact S.stableU ht (g ∘ X) (g ∘ Y) hU U V u v a b h
  · intro U r s h hsr
    have hg : NormBounded g := hb
    have he := S.diagonal ht hg U h hsr
    exact he.mono fun i hi ↦ hi.mono fun j hj ↦ by
      rw [dist_eq_norm]
      exact hj

end Kalton
