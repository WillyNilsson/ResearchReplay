import Cube.Stable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-! Any subsequential limit of gradients at zero extends to a linear
functional giving all directional increments. -/

namespace Cube.Rounding

open Finset Filter
open scoped Topology

noncomputable section

variable {ι : Type*}

def realVec (a : Grid ι) : ι → ℝ := fun i => (a i : ℝ)

@[simp] theorem realVec_zero : realVec (0 : Grid ι) = 0 := by ext; simp [realVec]
@[simp] theorem realVec_add (a b : Grid ι) :
    realVec (a + b) = realVec a + realVec b := by ext; simp [realVec]
@[simp] theorem realVec_neg (a : Grid ι) : realVec (-a) = -realVec a := by ext; simp [realVec]

variable [DecidableEq ι]

def axis (i : ι) : Grid ι := Pi.single i 1

@[simp] theorem realVec_axis (i : ι) : realVec (axis i) = Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [realVec, axis]
  · simp [realVec, axis, h]

variable [Fintype ι]

/-- Additivity and the generating property of the coordinate axes. -/
theorem jump_limit {F : ℕ → Grid ι → ℝ} {a : ι → ℝ}
    (h : ∀ i x, Tendsto (fun m => jump (axis i) (F m) x) atTop (𝓝 (a i))) (v x : Grid ι) :
    Tendsto (fun m => jump v (F m) x) atTop (𝓝 (a ⬝ᵥ realVec v)) := by
  let K : AddSubgroup (Grid ι) :=
    { carrier := {u | ∀ y, Tendsto (fun m => jump u (F m) y) atTop (𝓝 (a ⬝ᵥ realVec u))}
      zero_mem' := by
        intro y
        simp [jump]
      add_mem' := by
        intro u v hu hv y
        rw [realVec_add, dotProduct_add]
        exact ((hu y).add (hv (y + u))).congr (by intro m; unfold jump; rw [add_assoc]; ring)
      neg_mem' := by
        intro u hu y
        rw [realVec_neg, dotProduct_neg]
        exact (hu (y - u)).neg.congr (by intro m; simp [jump, sub_eq_add_neg, add_comm]) }
  have ha (i : ι) : axis i ∈ K := by
    intro y
    simpa [dotProduct_single] using h i y
  have he : ∑ i, v i • axis i = v := by
    ext j
    simp [sum_apply, axis, Pi.single_apply]
  have hv : v ∈ K := he ▸ K.sum_mem (fun i _ => K.zsmul_mem (ha i) (v i))
  exact hv x

/-- Two occurrences of each axis in the channel list suffice. -/
def HasAxes (D : List (Grid ι)) : Prop :=
  ∀ i, axis i ∈ D ∧ ∀ j, axis j ∈ D.erase (axis i)

variable {D : List (Grid ι)} {f : Grid ι → ℝ} {C : ℝ}

theorem mixed_zero (hd : HasAxes D) (hf : ∀ x, |f x| ≤ C) (i j : ι) (x : Grid ι) :
    Tendsto (fun m => jump (axis j) (jump (axis i) (walk D m f)) x) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (1/2 : ℝ)^m * (4*C)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const (4*C)
  have he := jump_jump_bound (hd i).1 ((hd i).2 j) hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ht.neg : Tendsto (fun m => -((1/2 : ℝ)^m * (4*C))) atTop (𝓝 0)) ht
    (fun m => (abs_le.mp (he m x)).1) (fun m => (abs_le.mp (he m x)).2)

/-- The normalized directional increment tends to the same linear expression
at every starting point and for every integral vector. -/
theorem gradient_limit (hd : HasAxes D) (hf : ∀ x, |f x| ≤ C) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {a : ι → ℝ}
    (h : ∀ i, Tendsto (fun m => jump (axis i) (walk D (φ m) f) 0) atTop (𝓝 (a i)))
    (v x : Grid ι) :
    Tendsto (fun m => jump v (walk D (φ m) f) x) atTop (𝓝 (a ⬝ᵥ realVec v)) := by
  refine jump_limit (F := fun m => walk D (φ m) f) ?_ v x
  intro i y
  have hh := jump_limit (F := fun m => jump (axis i) (walk D m f))
    (a := 0) (fun j z => mixed_zero hd hf i j z) y 0
  have hu := (hh.comp hφ.tendsto_atTop).add (h i)
  simpa only [Function.comp_def, jump, zero_add, sub_add_cancel, zero_dotProduct] using hu

end
end Cube.Rounding
