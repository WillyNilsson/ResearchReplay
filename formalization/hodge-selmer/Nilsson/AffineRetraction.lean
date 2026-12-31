module

public import Nilsson.AffineLabels
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Algebra.Rat

/-!
The rational retraction of all real positions onto the translation
parameter space intertwines integral affine maps and sends every
weighted straight displacement to an integral vertex relation.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I : Type*} [DecidableEq I] [Fintype I] {s : ℕ}

abbrev Place (I : Type*) := I → ℝ
abbrev RealChain (I : Type*) := Chain (Place I) I

def evalLinear (τ : Fin s → ℝ) : Param s →ₗ[ℚ] ℝ where
  toFun := evaluate τ
  map_add' a b := by simp [evaluate,add_mul,Finset.sum_add_distrib]
  map_smul' q a := by
    simp only [evaluate,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,
      RingHom.id_apply,Rat.smul_def,Finset.mul_sum]

theorem retract_exists (τ : Fin s → ℝ) (hτ : LinearIndependent ℚ τ) :
    ∃ r : ℝ →ₗ[ℚ] Param s, ∀ a, r (evaluate τ a) = a := by
  obtain ⟨r,hr⟩ := (evalLinear τ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun a ha => (evaluate_zero τ hτ a).mp ha)
  exact ⟨r,fun a => DFunLike.congr_fun hr a⟩

def shrink (r : ℝ →ₗ[ℚ] Param s) (x : Place I) : Point I s := fun i => r (x i)

def AffineMap.move (A : AffineMap I s) (τ : Fin s → ℝ) (x : Place I) : Place I :=
  fun i => (∑ j, (A.matrix i j : ℝ) * x j) + develop τ A.shift i

omit [DecidableEq I] in
theorem move_develop (A : AffineMap I s) (τ : Fin s → ℝ) (P : Point I s) :
    A.move τ (develop τ P) = develop τ (A.point P) :=
  funext fun i => (A.develop_point τ P i).symm

omit [DecidableEq I] in
theorem shrink_move (A : AffineMap I s) {τ : Fin s → ℝ} {r : ℝ →ₗ[ℚ] Param s}
    (hr : ∀ a, r (evaluate τ a) = a) (x : Place I) :
    shrink r (A.move τ x) = A.point (shrink r x) := by
  funext i t
  simp only [shrink,AffineMap.move,develop,AffineMap.point,map_add,map_sum,
    ← zsmul_eq_mul,map_zsmul,hr,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]

omit [DecidableEq I] [Fintype I] in
theorem shrink_straight (r : ℝ →ₗ[ℚ] Param s) (x y : Place I) (d : I → ℤ)
    (t : ℝ) (ht : ∀ i, y i = x i + (d i : ℝ)*t) :
    shrink r y = shrink r x + fun i => d i • r t := by
  funext i
  simp only [shrink,ht,← zsmul_eq_mul,map_add,map_zsmul,Pi.add_apply]

theorem shrink_boundary (r : ℝ →ₗ[ℚ] Param s) (x y : Place I) (d : I → ℤ)
    (t : ℝ) (ht : ∀ i, y i = x i + (d i : ℝ)*t) :
    graphLinear I s (label (shrink r y) d - label (shrink r x) d) = 0 := by
  rw [shrink_straight r x y d t ht]
  apply LinearMap.mem_ker.mp
  apply graph_boundaries
  exact long_mem_short (basisVertex I (Param s)) (shrink r x) (r t) d

end Nilsson.Affine.Edge
