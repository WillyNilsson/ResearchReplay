import Borel.SignBalance
import Mathlib.Data.Fintype.BigOperators

/-!
# From balanced signs to bounded Borel real flows

No measurability assumptions on the partial bijections are needed for
this implication. The flow coefficients themselves are measurable.
-/

noncomputable section
namespace SignBalance
open MeasureTheory Filter Topology Set
open scoped Classical

variable {X I : Type*} [MeasurableSpace X] [Fintype I]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- At a point outside the target, a partial motion has no incoming edge. -/
def incoming (g : PartialEquiv X X) (h : X → ℝ) (x : X) : ℝ :=
  if x ∈ g.target then h (g.symm x) else 0

/-- Exact row and column sums and the support of each coefficient. -/
structure Traffic (g : I → PartialEquiv X X) (c : ℝ) (f : X → ℝ)
    (h : I → X → ℝ) : Prop where
  measurable : ∀ i, Measurable (h i)
  nonneg : ∀ i x, 0 ≤ h i x
  support : ∀ i x, x ∉ (g i).source → h i x = 0
  row : ∀ x, ∑ i, h i x = c + (1 + f x) / 2
  column : ∀ x, ∑ i, incoming (g i) (h i) x = c + (1 - f x) / 2

variable {g : I → PartialEquiv X X} {c : ℝ} {f : X → ℝ} {h : I → X → ℝ}

omit [IsProbabilityMeasure μ] in
theorem Traffic.bound (hh : Traffic g c f h) (hf : Balanced μ f) (i : I) (x : X) :
    h i x ≤ c + 1 := by
  have he : h i x ≤ ∑ j, h j x :=
    Finset.single_le_sum (fun j _ => hh.nonneg j x) (Finset.mem_univ _)
  rw [hh.row] at he
  linarith [(abs_le.mp (hf.2.2 x)).2]

theorem Traffic.divergence (hh : Traffic g c f h) (x : X) :
    (∑ i, h i x) - (∑ i, incoming (g i) (h i) x) = f x := by
  rw [hh.row, hh.column]
  ring

/-- For any fixed list of partial bijections, the same traffic overhead
for balanced signs suffices for all balanced functions in the unit ball.
All identities hold at every point. -/
theorem realTraffic (hc : 0 ≤ c) (hcut : Cuts μ)
    (hs : ∀ b, Sign μ b → ∃ k, Traffic g c b k)
    (hf : Balanced μ f) :
    ∃ k, Traffic g c f k ∧ ∀ i x, k i x ≤ c + 1 := by
  obtain ⟨a, b, _, ha, hm, hb, hv, _, _⟩ := convexSigns hcut hf
  choose q hq using fun n => hs (b n) (hb n)
  let k := fun (i : I) (x : X) => ∑' n, a n * q n i x
  have hsum (i : I) (x : X) : HasSum (fun n => a n * q n i x) (k i x) := by
    apply Summable.hasSum
    apply Summable.of_norm_bounded (hm.mul_right |c + 1|).summable
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha n) ((hq n).nonneg i x)),
      abs_of_nonneg (add_nonneg hc zero_le_one)]
    exact mul_le_mul_of_nonneg_left ((hq n).bound (hb n).1 i x) (ha n)
  have he : Traffic g c f k := by
    constructor
    · intro i
      apply measurable_of_tendsto_metrizable
        (f := fun m x => ∑ n ∈ Finset.range m, a n * q n i x)
      · intro m
        exact Finset.measurable_fun_sum _ fun n _ => ((hq n).measurable i).const_mul _
      · exact tendsto_pi_nhds.mpr fun x => (hsum i x).tendsto_sum_nat
    · exact fun i x => (hsum i x).nonneg fun n => mul_nonneg (ha n) ((hq n).nonneg i x)
    · intro i x hx
      simp only [k, fun n => (hq n).support i x hx, mul_zero, tsum_zero]
    · intro x
      have ht := hasSum_sum (s := Finset.univ) (fun i _ => hsum i x)
      apply ht.unique
      have hl := (hm.mul_right c).add ((hm.add (hv x)).div_const 2)
      rw [one_mul] at hl
      apply hl.congr_fun
      intro n
      rw [← Finset.mul_sum, (hq n).row]
      ring
    · intro x
      have hi (i : I) : HasSum (fun n => a n * incoming (g i) (q n i) x)
          (incoming (g i) (k i) x) := by
        by_cases hx : x ∈ (g i).target
        · simpa only [incoming, if_pos hx] using hsum i ((g i).symm x)
        · simp [incoming, hx]
      have ht := hasSum_sum (s := Finset.univ) (fun i _ => hi i)
      apply ht.unique
      have hl := (hm.mul_right c).add ((hm.sub (hv x)).div_const 2)
      rw [one_mul] at hl
      apply hl.congr_fun
      intro n
      rw [← Finset.mul_sum, (hq n).column]
      ring
  exact ⟨k, he, he.bound hf⟩

end SignBalance
