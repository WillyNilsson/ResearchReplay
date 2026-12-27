import Cube.Gradient
import Cube.Dual

/-! A finite dyadic lifting for prescribed integral directions. -/

namespace Cube.Rounding

open Finset Filter
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : List (Grid ι)} {M : Finset (Grid ι)}

def atom (z : M) (x : Grid ι) : ℝ := if x = z.val then 1 else 0

def extend (f : M → ℝ) (x : Grid ι) : ℝ := ∑ z : M, atom z x * f z

omit [DecidableEq ι] in
@[simp] theorem extend_self (f : M → ℝ) (x : M) : extend f x.val = f x := by
  simp [extend, atom, ite_mul]

/-- Every channel acts by an average of forward differences in that direction.
The displayed order form suffices and does not require choosing transport plans. -/
def Channels (M : Finset (Grid ι)) (D : List (Grid ι)) (A : M → ι → ℝ) : Prop :=
  ∀ v ∈ D, ∀ (f : M → ℝ) (lo hi : ℝ),
    (∀ x y : M, x.val + v = y.val → f y - f x ∈ Set.Icc lo hi) →
      value A (realVec v) f ∈ Set.Icc lo hi

theorem Stable.subseq (hs : Stable M D) (hd : HasAxes D) :
    ∃ (A : M → ι → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ z i,
      Tendsto (fun m => jump (axis i) (walk D (φ m) (atom z)) 0) atTop (𝓝 (A z i)) := by
  let seq : ℕ → M → ι → ℝ := fun m z i => jump (axis i) (walk D m (atom z)) 0
  let box : Set (M → ι → ℝ) := {u | ∀ z i, u z i ∈ Set.Icc (-1 : ℝ) 1}
  have hc : IsCompact box := isCompact_pi_infinite fun z =>
    isCompact_pi_infinite fun i => isCompact_Icc
  have hb (m : ℕ) : seq m ∈ box := by
    intro z i
    refine hs.start (hd i).1 ?_ m
    intro x _ _
    simp only [jump, atom, Set.mem_Icc]
    split <;> split <;> norm_num
  obtain ⟨A, _, φ, hφ, ht⟩ := hc.tendsto_subseq hb
  exact ⟨A, φ, hφ, fun z i => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht z) i⟩

/-- Finite analogue of directional averaging with a periodized smooth kernel. -/
theorem Stable.lifting (hs : Stable M D) (hd : HasAxes D) :
    ∃ A : M → ι → ℝ, Channels M D A := by
  obtain ⟨A, φ, hφ, ht⟩ := hs.subseq hd
  refine ⟨A, fun v hv f lo hi hb => ?_⟩
  have he (m : ℕ) : jump v (walk D (φ m) (extend f)) 0 ∈ Set.Icc lo hi := by
    refine hs.start hv ?_ _
    intro x hx hxa
    have := hb ⟨x, hx⟩ ⟨x+v, hxa⟩ rfl
    change f ⟨x+v, hxa⟩ - f ⟨x, hx⟩ ∈ Set.Icc lo hi at this
    rw [← extend_self f ⟨x+v, hxa⟩, ← extend_self f ⟨x, hx⟩] at this
    exact this
  have hl (z : M) :
      Tendsto (fun m => jump v (walk D (φ m) (atom z)) 0 * f z) atTop
        (𝓝 ((A z ⬝ᵥ realVec v) * f z)) := by
    have ha (x : Grid ι) : |atom z x| ≤ 1 := by unfold atom; split <;> norm_num
    exact (gradient_limit hd ha hφ (ht z) v 0).mul_const (f z)
  refine isClosed_Icc.mem_of_tendsto (tendsto_finset_sum univ (fun z _ => hl z)) ?_
  exact Eventually.of_forall fun m => by
    rw [← jump_combo]
    exact he m

end
end Cube.Rounding
