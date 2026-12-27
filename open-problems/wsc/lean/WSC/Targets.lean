import WSC.Averages
import Kalton.Diagonal
import Kalton.Commutation

/-!
# Reflexive and stable targets

For a reflexive target we use the improved diagonal constant two.
For a stable target no change of distance is needed.
-/
noncomputable section
open Set Filter
namespace WSC

local instance : Countable ℚ≥0 :=
  (show Function.Injective (fun w : ℚ≥0 ↦ (w : ℚ)) from NNRat.coe_injective).countable

theorem flip_neg {P Q : Law} {D : Kernel} {r : ℝ} :
    (¬∀ᶠ i in P, ∀ᶠ j in Q, r ≤ D i j) ↔
      ∀ᶠ i in P, ∀ᶠ j in Q, D i j < r := by
  simp only [← Ultrafilter.eventually_not,not_le]

theorem flip_neg' {P Q : Law} {D : Kernel} {r : ℝ} :
    (¬∀ᶠ i in P, ∀ᶠ j in Q, D i j < r) ↔
      ∀ᶠ i in P, ∀ᶠ j in Q, r ≤ D i j := by
  simp only [← Ultrafilter.eventually_not,not_lt]

theorem commute {D : Kernel} (h : Kalton.StableU D)
    (hc : ∀ i j, D i j = D j i) {M : ℝ} (hb : ∀ i j, D i j ∈ Icc 0 M) :
    Commutes D := by
  intro r P Q hf
  obtain ⟨s,hs,hh⟩ := hf
  obtain ⟨t,ht,ht'⟩ := exists_between hs
  refine ⟨t,ht,?_⟩
  by_contra hn
  have he := h.swap_countable (u := id) (v := id) hb (flip_neg.mp hn) ht'
  obtain ⟨i,hi,hi'⟩ := (he.and hh).exists
  obtain ⟨j,hj,hj'⟩ := (hi.and hi').exists
  exact ((hc i j).trans_lt hj).not_ge hj'

variable {Y : Type*} [MetricSpace Y]

/-- Every bounded family has a commuting minorant that controls distances
in the nested product of any law with itself. -/
def Control (Y : Type*) [MetricSpace Y] (C : ℝ) : Prop :=
  ∀ (f : Trace → Y) (M : ℝ), (∀ i j, dist (f i) (f j) ≤ M) →
    ∃ D : Kernel, Commutes D ∧ (∀ i j, D i j ≤ dist (f i) (f j)) ∧
      ∀ (U : Law) (s r : ℝ), C*r < s →
        (∀ᶠ i in U, ∀ᶠ j in U, s ≤ dist (f i) (f j)) → Far D r U U

theorem stable_control (h : Kalton.StableU (dist : Y → Y → ℝ)) : Control Y 1 := by
  intro f M hM
  let D : Kernel := fun i j ↦ dist (f i) (f j)
  have he : Kalton.StableU D := fun X Z ↦ h (f ∘ X) (f ∘ Z)
  refine ⟨D,commute he (fun i j ↦ dist_comm _ _)
    (M := M) (fun i j ↦ ⟨dist_nonneg,hM i j⟩), fun _ _ ↦ le_rfl,?_⟩
  exact fun _ s r hr hh ↦ ⟨s,by linarith,hh⟩

theorem reflexive_control {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hr : Kalton.ReflexiveSpace Y) : Control Y 2 := by
  intro f M hM
  have hb : Kalton.NormBounded f := by
    refine ⟨M + ‖f []‖ + 1, ?_, ?_⟩
    · linarith [hM [] [],dist_nonneg (x := f []) (y := f []),norm_nonneg (f [])]
    · intro i
      have hh := hM i []
      rw [dist_eq_norm] at hh
      linarith [norm_le_norm_sub_add (f i) (f [])]
  obtain ⟨D,hd,hc,he,ha⟩ := Kalton.diagonal_restriction hr f hb
  have hD (i j) : D i j ≤ dist (f i) (f j) := by
    rw [dist_eq_norm]
    exact (he i j).2
  have hB (i j) : D i j ∈ Icc 0 M :=
    ⟨(by positivity : 0 ≤ ‖f i - f j‖ / 3).trans (he i j).1,(hD i j).trans (hM i j)⟩
  refine ⟨D,commute hd hc hB,hD,?_⟩
  intro V s r hsr hh
  obtain ⟨a,har,has⟩ := exists_between (by linarith : r < s/2)
  refine ⟨a,har,flip_neg'.mp ?_⟩
  intro hn
  obtain ⟨i,hi,hi'⟩ := ((ha V a s hn (by linarith)).and hh).exists
  obtain ⟨_,hj,hj'⟩ := (hi.and hi').exists
  exact hj.not_ge hj'

end WSC
