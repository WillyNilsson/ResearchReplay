module

public import Nilsson.ShaEigenReduction

/-! Integral lattices compatible with the trace form and multiplication
by the power-basis generator. Symmetry and self-adjointness descend. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil
open Matrix Polynomial Algebra

variable {k B : Type*} [Field k] [Field B] [Algebra k B]

structure Model (p : PowerBasis k B) (α : B) (R K : Type*)
    [CommRing R] [Field K] [Algebra R K] [Algebra k K] where
  T : Matrix (Fin p.dim) (Fin p.dim) R
  G : Matrix (Fin p.dim) (Fin p.dim) R
  D : Matrix (Fin p.dim) (Fin p.dim) K
  unit : IsUnit G.det
  iso : D.det ≠ 0
  congr : G.map (algebraMap R K) = Dᵀ * (first p α).map (algebraMap k K) * D
  action : D * T.map (algebraMap R K) = (leftMulMatrix p.basis p.gen).map (algebraMap k K) * D

namespace Model
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [Algebra k K]
  {p : PowerBasis k B} {α : B} (M : Model p α R K)

theorem polynomial :
    M.T.charpoly.map (algebraMap R K) = (minpoly k p.gen).map (algebraMap k K) := by
  rw [← Matrix.charpoly_map,← Matrix.charpoly_eq_of_mul_eq_mul M.iso M.action.symm,
    Matrix.charpoly_map,charpoly_leftMulMatrix]

theorem embedding (a : R) (ha : M.T.charpoly.IsRoot a) :
    ∃ f : B →ₐ[k] K, f p.gen = algebraMap R K a ∧
      f (deriv p) = algebraMap R K (M.T.charpoly.derivative.eval a) := by
  have he : aeval (algebraMap R K a) (minpoly k p.gen) = 0 := by
    rw [← eval_map_algebraMap,← M.polynomial,eval_map,eval₂_at_apply,ha.eq_zero,map_zero]
  refine ⟨p.lift _ he,p.lift_gen _ he,?_⟩
  rw [deriv,p.lift_aeval,← eval_map_algebraMap,← derivative_map,
    ← M.polynomial,derivative_map,eval_map,eval₂_at_apply]

theorem adjoint_field :
    (M.T.map (algebraMap R K))ᵀ * M.G.map (algebraMap R K) =
      M.G.map (algebraMap R K) * M.T.map (algebraMap R K) := by
  have ht : ((leftMulMatrix p.basis p.gen).map (algebraMap k K))ᵀ *
      (first p α).map (algebraMap k K) = (first p α).map (algebraMap k K) *
      (leftMulMatrix p.basis p.gen).map (algebraMap k K) := by
    have hh : (first p α * leftMulMatrix p.basis p.gen).IsSymm := by
      rw [first,twisted,Matrix.mul_assoc,← map_mul]
      exact symmetric _ _
    have ha : (first p α).IsSymm := symmetric _ _
    have hh' := hh.map (algebraMap k K)
    rw [Matrix.map_mul] at hh'
    rw [← (ha.map (algebraMap k K)).eq,← transpose_mul, (ha.map (algebraMap k K)).eq,hh'.eq]
  rw [M.congr,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,M.action,transpose_mul,
    Matrix.mul_assoc _ _ ((first p α).map _),ht]
  simp only [Matrix.mul_assoc,M.action]

variable [IsFractionRing R K]

theorem adjoint : M.Tᵀ * M.G = M.G * M.T := by
  have h := M.adjoint_field
  have hh : (M.Tᵀ * M.G).map (algebraMap R K) = (M.G * M.T).map (algebraMap R K) := by
    rw [Matrix.map_mul,Matrix.map_mul]
    exact h
  exact Matrix.ext fun i j => IsFractionRing.injective R K (congrFun (congrFun hh i) j)

end Model
end Nilsson.ShaBase.Pencil
end
