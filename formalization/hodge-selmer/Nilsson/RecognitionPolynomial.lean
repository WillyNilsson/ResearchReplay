module

public import Nilsson.RecognitionRepresentation

/-! The representation on any finite tensor word is polynomial in
ordinary matrix entries. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix
open scoped TensorProduct

variable {K I W : Type*} [Field K] [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module K W] (b : Basis I K W) (u v : W ≃ₗ[K] W)

local notation "Aut" => (W ≃ₗ[K] W)

theorem representation_apply (n : ℕ) (x : Tensor K I n) :
    representation b n u x = power (mat b u) n *ᵥ x := rfl

theorem poly_entry (n : ℕ) (i j : Word I n) :
    (fun u : Aut => power (mat b u) n i j) ∈ MatrixClosure.poly K W := by
  let f (k : Fin n) := MatrixClosure.entry (b (j k)) (b.coord (i k))
  have he : (fun u : Aut => power (mat b u) n i j) = ∏ k, f k := by
    funext a
    rw [Finset.prod_apply,power_apply]
    exact Finset.prod_congr rfl fun k _ => LinearMap.toMatrix_apply b b a.toLinearMap _ _
  rw [he]
  exact Subalgebra.prod_mem _ (fun k _ => MatrixClosure.entry_mem _ _)

theorem poly_coord (n : ℕ) (x : Tensor K I n) (i : Word I n) :
    (fun u : Aut => representation b n u x i) ∈ MatrixClosure.poly K W := by
  have he : (fun u : Aut => representation b n u x i) =
      ∑ j, (fun u : Aut => power (mat b u) n i j) * (fun _ => x j) := by
    funext a
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Subalgebra.sum_mem _ (fun j _ => mul_mem (poly_entry b n i j)
    ((MatrixClosure.poly K W).algebraMap_mem (x j)))

theorem poly_power (n : ℕ) : MatrixClosure.PolynomialAction (representation b n) := by
  intro x l
  let c := Pi.basisFun K (Word I n)
  have he : (fun u : Aut => l (representation b n u x)) =
      ∑ i, (fun u : Aut => representation b n u x i) * (fun _ => l (c i)) := by
    funext a
    have e := congrArg l (c.sum_repr (representation b n a x))
    rw [Finset.sum_apply]
    simp only [map_sum,map_smul,smul_eq_mul] at e
    exact e.symm
  rw [he]
  exact Subalgebra.sum_mem _ (fun i _ => mul_mem (poly_coord b n x i)
    ((MatrixClosure.poly K W).algebraMap_mem (l (c i))))

end Nilsson.Recognition

