import Kalton.Threshold

/-!
# The moving level argument and exchange of ultrafilters

Closedness of the cells lets us keep the limit of norming functionals in
the selected cells. Norm approximation at that one fixed functional then
controls its representatives on the entire bounded second family.
-/
noncomputable section
open Set Topology Filter Metric

namespace Kalton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ : Type*} {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {X : ι → E} {Y : κ → E} {x y : E} {r ε : ℝ}

theorem Level.capture (L : Level (Ball E)) {f : ι → Ball E} {g : Ball E}
    (h : Tendsto f U (𝓝 g)) :
    ∃ c ∈ L.cells, g ∈ c.carrier ∧ ∀ᶠ i in U, f i ∈ c.carrier := by
  letI : Fintype L.cells := L.finite.fintype
  have hh : ∀ᶠ i in U, ∃ c : L.cells, f i ∈ c.val.carrier := by
    refine Eventually.of_forall (fun i ↦ ?_)
    obtain ⟨c, hc, hfc⟩ := L.cover (f i)
    exact ⟨⟨c, hc⟩, hfc⟩
  obtain ⟨c, hc⟩ := Ultrafilter.eventually_exists_iff.mp hh
  exact ⟨c.val, c.property, c.val.closed.mem_of_tendsto h hc, hc⟩

namespace System

variable (S : System E)

/-- The difficult direction when the level moves with the second index. -/
theorem escape (hy : WeakLim V Y y) (hb : NormBounded Y) (hε : 0 < ε)
    (h : ∀ N : ℕ, ∀ᶠ j in V, ∃ n ≥ N,
      ∀ᶠ i in U, (S.level n).One (X i) (Y j) r) :
    ∀ᶠ i in U, ‖X i - y‖ ≤ r + 3 * ε := by
  choose f hf using fun i ↦ norming_sub (X i) y
  obtain ⟨g, hg⟩ := compact_limit U f
  obtain ⟨M, hM, hY⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (S.strong g (ε / M) (div_pos hε hM))
  obtain ⟨j, hj, hj'⟩ := ((h N).and (Metric.tendsto_nhds.mp (hy g) ε hε)).exists
  obtain ⟨n, hn, hL⟩ := hj
  obtain ⟨c, hc, hgc, hci⟩ := (S.level n).capture hg
  have h₁ : |ev g (Y j) - ev c.point (Y j)| ≤ ε := by
    apply (ev_diff_le _ _ _).trans
    have ht := mul_le_mul (hN n hn c hc hgc) (hY j) (norm_nonneg _) (div_pos hε hM).le
    rw [div_mul_cancel₀ _ hM.ne'] at ht
    exact ht
  have h₂ : |ev g (Y j) - ev g y| < ε := by simpa only [Real.dist_eq] using hj'
  have ht : Tendsto (fun i ↦ ev (f i) y) U (𝓝 (ev g y)) :=
    ((continuous_ev y).tendsto g).comp hg
  filter_upwards [hL, hci, Metric.tendsto_nhds.mp ht _ hε] with i hi hfi hi'
  have h₃ : |ev (f i) y - ev g y| < ε := by simpa only [Real.dist_eq] using hi'
  have h₄ := (abs_le.mp (hi c hc (f i) hfi)).2
  linarith [(abs_le.mp h₁).1, (abs_lt.mp h₂).2, (abs_lt.mp h₃).1, hf i]

/-- At one common level the two directed bounds are independent. -/
def Common (U : Ultrafilter ι) (V : Ultrafilter κ) (X : ι → E) (Y : κ → E)
    (x y : E) (r : ℝ) (n : ℕ) : Prop :=
  (∀ᶠ i in U, (S.level n).One (X i) y r) ∧ (∀ᶠ j in V, (S.level n).One (Y j) x r)

theorem second (hy : WeakLim V Y y) (hb : NormBounded Y) (hε : 0 < ε)
    (h : ∀ᶠ j in V, ∃ n, S.First U X x (Y j) r n) :
    ∃ n, S.Common U V X Y x y (r + 4 * ε) n := by
  rcases level_choice h with ⟨n, hn⟩ | he
  · obtain ⟨j, hj, hj'⟩ := (hn.and ((S.level n).near hy hε)).exists
    refine ⟨n, ?_, ?_⟩
    · filter_upwards [hj.1] with i hi
      apply (hi.change (z := y) ?_).mono (by linarith : r + ε ≤ r + 4 * ε)
      intro c hc
      rw [abs_sub_comm]
      exact hj' c hc
    · exact hn.mono (fun j hj ↦ hj.2.mono (by linarith))
  · have hX : ∀ᶠ i in U, ‖X i - y‖ ≤ r + 3 * ε := by
      refine S.escape hy hb hε (fun N ↦ ?_)
      filter_upwards [he N] with j hj
      obtain ⟨n, hn, hh⟩ := hj
      exact ⟨n, hn, hh.1⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (S.small x hε)
    have hY : ∀ᶠ j in V, ‖Y j - x‖ ≤ r + ε := by
      filter_upwards [he N] with j hj
      obtain ⟨n, hn, hh⟩ := hj
      exact hh.2.norm_le (hN n hn)
    obtain ⟨n, ha, hc⟩ := ((S.small x hε).and (S.small y hε)).exists
    refine ⟨n, ?_, ?_⟩
    · exact hX.mono (fun i hi ↦ ((S.level n).upper_one (x := X i) hc).mono (by linarith))
    · exact hY.mono (fun j hj ↦ ((S.level n).upper_one (x := Y j) ha).mono (by linarith))

/-- A bound for the first order of limits holds on a rectangle, with any
positive error. This gives both orders at once. -/
theorem rectangle (hx : WeakLim U X x) (hy : WeakLim V Y y) (hb : NormBounded Y)
    (h : ∀ᶠ j in V, ∀ᶠ i in U, S.rho (X i) (Y j) < r) (hε : 0 < ε) :
    ∃ A ∈ (U : Filter ι), ∃ B ∈ (V : Filter κ),
      ∀ i ∈ A, ∀ j ∈ B, S.rho (X i) (Y j) ≤ r + ε := by
  let δ := ε / 6
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨n, ha, hb'⟩ :=
    S.second hy hb hδ (h.mono (fun _ hj ↦ S.first hx hj hδ))
  let L := S.level n
  let A := {i | L.One (X i) y (r + δ + 4 * δ) ∧
    ∀ c ∈ L.cells, |ev c.point (X i) - ev c.point x| ≤ δ}
  let B := {j | L.One (Y j) x (r + δ + 4 * δ) ∧
    ∀ c ∈ L.cells, |ev c.point (Y j) - ev c.point y| ≤ δ}
  refine ⟨A, ha.and (L.near hx hδ), B, hb'.and (L.near hy hδ), ?_⟩
  intro i hi j hj
  apply (S.le_level (X i) (Y j) n).trans
  apply L.le_cost_bound
  · exact (hi.1.change hj.2).mono (by unfold δ; linarith)
  · exact (hj.1.change hi.2).mono (by unfold δ; linarith)

theorem exchange (hr : ReflexiveSpace E) (hX : NormBounded X) (hY : NormBounded Y)
    (h : ∀ᶠ j in V, ∀ᶠ i in U, S.rho (X i) (Y j) < r) (hε : 0 < ε) :
    ∀ᶠ i in U, ∀ᶠ j in V, S.rho (X i) (Y j) ≤ r + ε := by
  obtain ⟨x, hx⟩ := exists_weakLim hr hX U
  obtain ⟨y, hy⟩ := exists_weakLim hr hY V
  obtain ⟨A, hA, B, hB, hh⟩ := S.rectangle hx hy hY h hε
  filter_upwards [hA] with i hi
  filter_upwards [hB] with j hj
  exact hh i hi j hj

end System
end Kalton
