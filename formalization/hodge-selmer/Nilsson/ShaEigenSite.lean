module

public import Nilsson.ShaEigenResidual

/-! A choice-free reading of the square bit in any compatible
unimodular lattice with separable reduction. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil.Model
open Matrix Polynomial Algebra IsLocalRing
open scoped Classical

variable {k B R K : Type*} [Field k] [Field B] [Algebra k B]
  [CommRing R] [Field K] [Algebra R K] [Algebra k K] [IsFractionRing R K]
  [HenselianLocalRing R] [IsIntegrallyClosed R]
  {p : PowerBasis k B} {α : B} (M : Model p α R K)

def residual (t : ResidueField R) (z : Fin p.dim → ResidueField R) :=
  (M.T.map (residue R)).charpoly.derivative.eval t * (z ⬝ᵥ (M.G.map (residue R) *ᵥ z))

def Readout (b : F) :=
  ∃ t, (M.T.map (residue R)).charpoly.IsRoot t ∧
    (∀ s, (M.T.map (residue R)).charpoly.IsRoot s → s = t) ∧
    (∃ z, z ≠ 0 ∧ M.T.map (residue R) *ᵥ z = t • z) ∧
    ∀ z, z ≠ 0 → M.T.map (residue R) *ᵥ z = t • z →
      M.residual t z ≠ 0 ∧ squareBit (M.residual t z) = b

variable [FiniteDimensional k B] [Algebra.IsSeparable k B]

theorem readout (odd : (2 : ResidueField R) ≠ 0)
    (sep : (M.T.map (residue R)).charpoly.Separable)
    (f : B →ₐ[k] K) (unique : ∀ f' : B →ₐ[k] K, f' = f) :
    M.Readout (squareBit (f α)) := by
  obtain ⟨t,ht,uniq⟩ := M.one_root sep f unique
  have hs := simple_of_separable _ sep t ht
  refine ⟨t,ht,uniq,vector_of_root _ _ ht,fun z hz eig => ?_⟩
  refine ⟨value_ne M.T M.G t ht hs z hz eig M.adjoint M.unit,?_⟩
  unfold squareBit residual
  simp only [M.evaleigen odd f unique t ht hs z hz eig]

end Nilsson.ShaBase.Pencil.Model
end
