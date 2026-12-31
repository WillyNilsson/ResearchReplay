module

public import Nilsson.RecognitionFix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A perfect two-slot tensor in the collection gives invertibility
over every commutative base algebra, including the universal one. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I]
variable (D : Family K I) (g : Matrix I I A)

def unpack (c : Tensor K I 2) : Matrix I I K :=
  Matrix.of (fun i j => c ((finTwoArrowEquiv I).symm (i,j)))

theorem congruence (c : Tensor K I 2) (hc : power g 2 *ᵥ base A c = base A c) :
    g * (unpack c).map (algebraMap K A) * gᵀ = (unpack c).map (algebraMap K A) := by
  ext i j
  let e := (finTwoArrowEquiv I).symm
  have he := congrFun hc (e (i,j))
  rw [Matrix.mulVec_apply,dotProduct,← Equiv.sum_comp e,Fintype.sum_prod_type] at he
  rw [Matrix.mul_apply,← show base A c (e (i,j)) =
      (unpack c).map (algebraMap K A) i j from rfl,← he,Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  change g i a * algebraMap K A (c (e (a,b))) * g j b =
    power g 2 (e (i,j)) (e (a,b)) * _
  rw [power_apply,Fin.prod_univ_two,mul_right_comm]
  rfl

variable [DecidableEq I]

def Perfect : Prop :=
  ∃ c ∈ D 2, ∃ d : Matrix I I K, unpack c * d = 1

theorem inverse_exists (hc : Perfect D) (hg : Fix D g) :
    ∃ a : Matrix I I A, a*g = 1 ∧ g*a = 1 := by
  obtain ⟨c,hc,d,hd⟩ := hc
  let f := algebraMap K A
  let a := (unpack c).map f * gᵀ * d.map f
  have h : g*a = 1 := by
    unfold a f
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,congruence g c (hg 2 c hc),← Matrix.map_mul,hd,
      Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨a,mul_eq_one_comm.mp h,h⟩

end Nilsson.Recognition

