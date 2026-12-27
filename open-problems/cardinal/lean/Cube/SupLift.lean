import Cube.Certificate
import Cube.Lift

/-! Isometries of sup space from the dyadic lifting. -/

namespace Cube.Rounding

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : List (Grid ι)} {M : Finset (Grid ι)} {A : M → ι → ℝ}

def HasSigns (D : List (Grid ι)) : Prop := ∀ s, Sign s → ∃ v ∈ D, realVec v = s

theorem Channels.pull_axis (hc : Channels M D A) (hd : HasAxes D) (i : ι) (f : M → ℝ)
    {c : ℝ} (hf : ∀ x y : M, x.val + axis i = y.val → f y - f x = c) : pull A f i = c := by
  have he := hc (axis i) (hd i).1 f c c (by
    intro x y he
    rw [hf x y he]
    exact ⟨le_rfl, le_rfl⟩)
  simpa only [value_pull, realVec_axis, dotProduct_single, mul_one, Set.Icc_self,
    Set.mem_singleton_iff] using he

theorem Channels.mass (hc : Channels M D A) (hd : HasAxes D) : ∑ z, A z = 0 := by
  funext i
  have he := hc.pull_axis hd i (fun _ => 1) (c := 0) (by intro x y _; simp)
  simpa [pull] using he

def coord (M : Finset (Grid ι)) (i : ι) (z : M) : ℝ := z.val i

omit [DecidableEq ι] in
theorem coord_lip (M : Finset (Grid ι)) (i : ι) : UnitLip (coord M i) := by
  intro x y
  have he := dist_le_pi_dist x.val y.val i
  rw [Int.dist_eq] at he
  exact (le_abs_self _).trans he

theorem Channels.coord_pull (hc : Channels M D A) (hd : HasAxes D) (i : ι) :
    pull A (coord M i) = Pi.single i 1 := by
  funext j
  apply hc.pull_axis hd j
  intro x y he
  simp only [coord, ← he, Pi.add_apply, Int.cast_add, add_sub_cancel_left]
  by_cases h : i = j
  · subst j
    simp [axis]
  · simp [axis, h, Ne.symm h]

omit [DecidableEq ι] in
theorem Channels.upper (hc : Channels M D A) (hs : HasSigns D)
    (s : ι → ℝ) (hv : Sign s) (f : M → ℝ) (hf : UnitLip f) : value A s f ≤ 1 := by
  obtain ⟨v, hdv, rfl⟩ := hs s hv
  suffices hh : value A (realVec v) f ∈ Set.Icc (-1 : ℝ) 1 from hh.2
  apply hc v hdv
  intro x y he
  have hdist : dist y x ≤ 1 := by
    change dist y.val x.val ≤ 1
    rw [← he]
    refine (dist_pi_le_iff zero_le_one).mpr fun i => ?_
    have hi : (v i : ℝ) = 1 ∨ (v i : ℝ) = -1 := hv i
    rcases hi with h | h <;> simp [Int.dist_eq, h]
  exact ⟨by linarith [hf x y, dist_comm x y], (hf y x).trans hdist⟩

theorem Channels.isometric (hc : Channels M D A) (hd : HasAxes D) (hs : HasSigns D) :
    Isometric A := by
  refine isometric_of_certificate (hc.mass hd) (hc.upper hs) fun i => ?_
  exact ⟨coord M i, coord_lip M i, fun u => by
    rw [value_pull, hc.coord_pull hd, single_dotProduct, one_mul]⟩

theorem Stable.isometry (hm : Stable M D) (hd : HasAxes D) (hs : HasSigns D) :
    ∃ A : M → ι → ℝ, Isometric A := by
  obtain ⟨A, ha⟩ := hm.lifting hd
  exact ⟨A, ha.isometric hd hs⟩

end
end Cube.Rounding
