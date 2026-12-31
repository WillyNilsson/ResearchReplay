module

public import Nilsson.RecognitionBase
public import Nilsson.RecognitionDual
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! A single positive metric on degree one suffices for
nondegeneracy in every generated tensor degree. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I] [DecidableEq I] {m n : ℕ}

variable (D : Family K I) (G : Matrix I I K)
variable (E : Type*) [Field E] [Algebra K E]
local notation "H" => G.map (algebraMap K E)

omit [DecidableEq I] in
theorem value_base (x : Tensor K I n) :
    algebraMap K E (x ⬝ᵥ power G n *ᵥ x) = base E x ⬝ᵥ power H n *ᵥ base E x := by
  rw [RingHom.map_dotProduct,power_map]
  have e : algebraMap K E ∘ (power G n *ᵥ x) =
      (power G n).map (algebraMap K E) *ᵥ base E x :=
    funext (fun i => RingHom.map_mulVec _ _ _ i)
  rw [e]
  rfl

variable [LinearOrder E] [IsStrictOrderedRing E]

structure Metric : Prop where
  gram : ∃ J C L : Matrix I I E, Fix D J ∧ H * J = Cᵀ * C ∧ L*C = 1

theorem positive_power (C L : Matrix I I E) (he : L*C = 1) (y : Tensor E I n)
    (hy : y ⬝ᵥ power (Cᵀ*C) n *ᵥ y = 0) : y = 0 := by
  rw [power_mul,power_transpose,← mulVec_mulVec,dotProduct_transpose_mulVec,
    dotProduct_self_eq_zero] at hy
  have e := congrArg (fun z => power L n *ᵥ z) hy
  simpa only [mulVec_mulVec,← power_mul,he,power_one,one_mulVec,mulVec_zero] using e

theorem metric_restricted (hc : Coform D G) (hp : Metric D G E) :
    Restricted G (generated D G) := by
  obtain ⟨⟨J,C,L,hJ,hg,hL⟩⟩ := hp
  intro k x hx hzero
  have hz := hzero x hx
  rw [beta,Matrix.toBilin'_apply'] at hz
  have hz' : base E x ⬝ᵥ power H k *ᵥ base E x = 0 := by
    rw [← value_base,hz,map_zero]
  have he : power J k *ᵥ base E x = base E x :=
    fixed_expression D G E J hJ (Coform.isometry D G E hc J hJ) x hx
  have hy : base E x = 0 := by
    apply positive_power E C L hL
    rw [← hg,power_mul,← mulVec_mulVec,he,hz']
  ext i
  apply (algebraMap K E).injective
  change algebraMap K E (x i) = algebraMap K E 0
  rw [map_zero]
  exact congrFun hy i

end Nilsson.Recognition

