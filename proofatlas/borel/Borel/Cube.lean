import Borel.Folding
import Borel.Scale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# The half-open Euclidean unit cube

The integer grid partitions space including all faces of all cubes. Taking
floors gives both uniqueness and a finite support bound on bounded sets.
-/

open Set Function Bornology
open scoped Classical
noncomputable section

namespace BorelRepair

variable {d : ℕ}

def cube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

def closedCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

theorem cube_sub (d : ℕ) : cube d ⊆ closedCube d :=
  fun _ hx i => ⟨(hx i).1, (hx i).2.le⟩

theorem measurableSet_cube (d : ℕ) : MeasurableSet (cube d) := by
  rw [cube, setOf_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) i).measurable

theorem measurableSet_closedCube (d : ℕ) : MeasurableSet (closedCube d) := by
  rw [closedCube, setOf_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) i).measurable

theorem isBounded_closedCube (d : ℕ) : IsBounded (closedCube d) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d, fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_one₀ (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
        exact (hx i).2)
    _ = _ := by simp

theorem isBounded_cube (d : ℕ) : IsBounded (cube d) :=
  (isBounded_closedCube d).subset (cube_sub d)

def intVec (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

private theorem cell_index {x : EuclideanSpace ℝ (Fin d)} {k : Fin d → ℤ}
    (h : x ∈ (fun v => v + intVec k) '' cube d) : (fun i => ⌊x i⌋) = k := by
  obtain ⟨v, hv, rfl⟩ := h
  funext i
  change ⌊v i + (k i : ℝ)⌋ = k i
  rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr (hv i), zero_add]

def cubeGrid {G : Motions (EuclideanSpace ℝ (Fin d))} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : MeasurableSet Y) (stable : ∀ f, G.allow f → ∀ x, f x ∈ Y ↔ x ∈ Y)
    (proper : ∀ f, G.allow f → (properMotions (EuclideanSpace ℝ (Fin d))).allow f)
    (shifts : ∀ k : Fin d → ℤ, G.allow (fun x => x + intVec k)) :
    Grid G Y (cube d) IsBounded (Fin d → ℤ) where
  shift k x := x + intVec k
  base := 0
  zero := by
    have e : intVec (0 : Fin d → ℤ) = 0 := by
      ext i
      change ((0 : ℤ) : ℝ) = 0
      exact Int.cast_zero
    funext x
    exact e.symm ▸ add_zero x
  allow := shifts
  hY := hY
  hQ := measurableSet_cube d
  stable := fun {f} => stable f
  covers x := by
    let k : Fin d → ℤ := fun i => ⌊x i⌋
    refine ⟨k, x - intVec k, fun i => ?_, sub_add_cancel _ _⟩
    exact ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
  unique := fun _ _ _ hi hj => (cell_index hi).symm.trans (cell_index hj)
  finite E hE := by
    obtain ⟨C, hC⟩ := hE.exists_norm_le
    have hs : {k : Fin d → ℤ | ∀ i, k i ∈ Icc ⌊-C⌋ ⌊C⌋}.Finite :=
      Set.Finite.pi' (t := fun _ => Icc ⌊-C⌋ ⌊C⌋) (fun _ => Set.finite_Icc _ _)
    refine ⟨hs.toFinset, fun k x hx hi => hs.mem_toFinset.mpr ?_⟩
    intro i
    have hu := (PiLp.norm_apply_le x i).trans (hC x hx)
    rw [Real.norm_eq_abs, abs_le] at hu
    rw [← cell_index hi]
    exact ⟨Int.floor_mono hu.1, Int.floor_mono hu.2⟩
  bounded_image hg hE := (proper_isometry (proper _ hg)).lipschitz.isBounded_image hE

end BorelRepair
#print axioms BorelRepair.cubeGrid
#print axioms BorelRepair.isBounded_cube
