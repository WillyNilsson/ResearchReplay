import Kalton.Metric

/-!
# Thresholds for the iterated limits

We avoid choosing numerical limits prematurely. A bound on one ordered
pair of ultrafilter limits yields the same bound, up to arbitrary error,
at a *single* common level. This file handles the first ultrafilter.
-/

noncomputable section
open Set Topology Filter Metric

namespace Kalton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {U : Ultrafilter ι} {X : ι → E} {x y z : E} {r s ε : ℝ}

/-- Either the witnesses concentrate on a single level, or witnesses can
be taken arbitrarily far out on an ultrafilter-large set. -/
theorem level_choice {P : ι → ℕ → Prop} (h : ∀ᶠ i in U, ∃ n, P i n) :
    (∃ n, ∀ᶠ i in U, P i n) ∨ ∀ N : ℕ, ∀ᶠ i in U, ∃ n ≥ N, P i n := by
  by_cases hc : ∃ n, ∀ᶠ i in U, P i n
  · exact Or.inl hc
  right
  intro N
  have ha : ∀ᶠ i in U, ∀ n ∈ Iic N, ¬ P i n :=
    (Set.finite_Iic N).eventually_all.mpr fun n _ ↦
      Ultrafilter.eventually_not.mpr (fun hn ↦ hc ⟨n, hn⟩)
  filter_upwards [h, ha] with i hi hno
  obtain ⟨n, hn⟩ := hi
  exact ⟨n, le_of_not_ge (fun he ↦ hno n he hn), hn⟩

theorem WeakLim.norm_le (hx : WeakLim U X x) (h : ∀ᶠ i in U, ‖X i - z‖ ≤ r) :
    ‖x - z‖ ≤ r := by
  obtain ⟨f, hf⟩ := norming_sub x z
  rw [← hf]
  apply le_of_tendsto ((hx f).sub_const (ev f z))
  filter_upwards [h] with i hi
  exact (le_abs_self _).trans ((ev_sub_le f (X i) z).trans hi)

namespace Level
variable {L : Level (Ball E)}

theorem One.mono (h : L.One x y r) (hrs : r ≤ s) : L.One x y s :=
  fun c hc f hf ↦ (h c hc f hf).trans hrs

theorem One.norm_le (h : L.One x y r) (hs : L.Small y ε) : ‖x-y‖ ≤ r + ε := by
  obtain ⟨f, hf⟩ := norming_sub x y
  obtain ⟨c, hc, hfc⟩ := L.cover f
  have h₁ := (abs_le.mp (h c hc f hfc)).2
  have h₂ := (abs_le.mp (hs c hc f hfc)).1
  linarith

theorem One.change (h : L.One x y r)
    (hs : ∀ c ∈ L.cells, |ev c.point z - ev c.point y| ≤ ε) :
    L.One x z (r + ε) := by
  intro c hc f hf
  have h' := hs c hc
  rw [abs_sub_comm] at h'
  exact (abs_sub_le _ (ev c.point y) _).trans (add_le_add (h c hc f hf) h')

theorem near (L : Level (Ball E)) (hx : WeakLim U X x) (hε : 0 < ε) :
    ∀ᶠ i in U, ∀ c ∈ L.cells, |ev c.point (X i) - ev c.point x| ≤ ε := by
  refine L.finite.eventually_all.mpr (fun c _ ↦ ?_)
  have h := Metric.tendsto_nhds.mp (hx c.point) _ hε
  simpa only [Real.dist_eq] using h.mono (fun _ hi ↦ le_of_lt hi)

theorem one_limit (hx : WeakLim U X x) (h : ∀ᶠ i in U, L.One z (X i) r) :
    L.One z x r := by
  intro c hc f hf
  apply le_of_tendsto ((tendsto_const_nhds.sub (hx c.point)).abs)
  filter_upwards [h] with i hi
  exact hi c hc f hf

end Level

namespace System

variable (S : System E)

/-- Both one-sided estimates after the first ultrafilter has been used. -/
def First (U : Ultrafilter ι) (X : ι → E) (x z : E) (r : ℝ) (n : ℕ) : Prop :=
  (∀ᶠ i in U, (S.level n).One (X i) z r) ∧ (S.level n).One z x r

theorem first (hx : WeakLim U X x) (h : ∀ᶠ i in U, S.rho (X i) z < r)
    (hε : 0 < ε) : ∃ n, S.First U X x z (r + ε) n := by
  have hh : ∀ᶠ i in U, ∃ n, (S.level n).cost (X i) z < r :=
    h.mono (fun _ hi ↦ S.approx hi)
  rcases level_choice hh with ⟨n, hn⟩ | he
  · refine ⟨n, ?_, Level.one_limit hx ?_⟩
    · exact hn.mono (fun i hi ↦ ((S.level n).left (X i) z).mono (by linarith))
    · exact hn.mono (fun i hi ↦ ((S.level n).right (X i) z).mono (by linarith))
  · have hhε : 0 < ε/2 := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (S.small z hhε)
    have hnorm : ∀ᶠ i in U, ‖X i - z‖ ≤ r + ε/2 := by
      filter_upwards [he N] with i hi
      obtain ⟨n, hn, hlt⟩ := hi
      exact (((S.level n).left (X i) z).mono hlt.le).norm_le (hN n hn)
    obtain ⟨n, ha, hb⟩ := ((S.small x hhε).and (S.small z hhε)).exists
    refine ⟨n, ?_, ?_⟩
    · filter_upwards [hnorm] with i hi
      exact ((S.level n).upper_one (x := X i) hb).mono (by linarith)
    · apply ((S.level n).upper_one (x := z) ha).mono
      rw [norm_sub_rev]
      linarith [hx.norm_le hnorm]

end System
end Kalton
