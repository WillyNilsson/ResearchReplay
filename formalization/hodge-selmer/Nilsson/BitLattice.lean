module

public import Nilsson.ShaEigenSite
import Mathlib.Tactic.Ring

/-! Construction of the second matrix in lattice coordinates.
The first residual matrix is symmetric, invertible and of square
determinant under the global square-norm condition. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil.Model
open Matrix Polynomial Module Algebra IsLocalRing
open scoped Classical

variable {k B R K : Type*} [Field k] [Field B] [Algebra k B]
  [CommRing R] [Field K] [Algebra R K] [Algebra k K]
  {p : PowerBasis k B} {α : B} (M : Model p α R K)

def H := -(M.G * M.T)

theorem second_congr :
    M.H.map (algebraMap R K) = M.Dᵀ * (second p α).map (algebraMap k K) * M.D := by
  rw [H,relation,Matrix.map_neg _ (map_neg (algebraMap R K)),Matrix.map_mul,M.congr,Matrix.map_neg _ (map_neg (algebraMap k K)),Matrix.map_mul]
  simp only [Matrix.mul_assoc,M.action,mul_neg,neg_mul]

variable [IsFractionRing R K]

theorem G_symmetric : M.G.IsSymm := by
  have hh : (M.G.map (algebraMap R K)).IsSymm := by
    have hs : (first p α).IsSymm := symmetric _ _
    rw [M.congr]
    change (_ * _ * _)ᵀ = _
    rw [transpose_mul,transpose_mul,transpose_transpose,(hs.map (algebraMap k K)).eq,
      Matrix.mul_assoc]
  exact Matrix.ext fun i j => IsFractionRing.injective R K (congrFun (congrFun hh.eq i) j)

theorem H_symmetric : M.H.IsSymm := by
  change (-(M.G * M.T))ᵀ = -(M.G * M.T)
  rw [transpose_neg,transpose_mul,M.G_symmetric.eq,M.adjoint]

variable [HenselianLocalRing R]

omit [IsFractionRing R K] in
theorem G_unit : IsUnit (M.G.map (residue R)).det := by
  have hu := M.unit.map (residue R)
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at hu
  exact hu

omit [IsFractionRing R K] in
theorem operator :
    -(M.G.map (residue R))⁻¹ * M.H.map (residue R) = M.T.map (residue R) := by
  rw [H,Matrix.map_neg _ (map_neg (residue R)),Matrix.map_mul,neg_mul_neg,nonsing_inv_mul_cancel_left _ _ M.G_unit]

variable [IsIntegrallyClosed R] [FiniteDimensional k B] [Algebra.IsSeparable k B]

theorem G_square (odd : (2 : ResidueField R) ≠ 0) (four : finrank k B = 4)
    (sq : IsSquare (norm k α)) :
    IsSquare (M.G.map (residue R)).det := by
  have hu := M.G_unit
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det] at hu ⊢
  rw [← square_residue K odd M.G.det hu.ne_zero,RingHom.map_det,RingHom.mapMatrix_apply,M.congr,
    det_mul,det_mul,det_transpose,← RingHom.mapMatrix_apply,← RingHom.map_det,Pencil.determinant p four]
  obtain ⟨z,hz⟩ := sq
  refine ⟨M.D.det * algebraMap k K z,?_⟩
  rw [hz,map_mul]
  ring

end Nilsson.ShaBase.Pencil.Model
end
