module

public import Nilsson.BitQuartic
public import Nilsson.BitFactor

/-! The two local requirements, with their exact additive density,
for the residual first form attached to the same arithmetic lattice. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil.Model
open Matrix Module Algebra IsLocalRing
open scoped Classical

variable {k B R K : Type*} [Field k] [Field B] [Algebra k B]
  [CommRing R] [Field K] [Algebra R K] [Algebra k K] [IsFractionRing R K]
  [HenselianLocalRing R] [IsIntegrallyClosed R] [Finite (ResidueField R)]
  {p : PowerBasis k B} {α : B} (M : Model p α R K)
  [FiniteDimensional k B] [Algebra.IsSeparable k B]

def localTest (D : Matrix (Fin p.dim) (Fin p.dim) (ResidueField R)) :=
  Bit.matrixTest (M.G.map (residue R)) D

def localDensity : ℚ :=
  (Nat.card {D // M.localTest D} : ℚ) /
  (Nat.card {D : Matrix (Fin p.dim) (Fin p.dim) (ResidueField R) // D.IsSymm} : ℚ)

theorem density (odd : (2 : ResidueField R) ≠ 0) (four : finrank k B = 4)
    (sq : IsSquare (norm k α)) :
    M.localDensity = (1 - (Nat.card (ResidueField R) : ℚ)⁻¹ ^ 2)^3 / 6 := by
  exact Bit.quartic odd _ (by rw [Fintype.card_fin,← p.finrank,four])
    (M.G_symmetric.map _) M.G_unit.ne_zero (M.G_square odd four sq)

def LocalResult (b : F) :=
  M.Readout b ∧ (M.localTest (M.H.map (residue R)) ↔ b = 0) ∧
  M.localDensity = (1 - (Nat.card (ResidueField R) : ℚ)⁻¹ ^ 2)^3 / 6

theorem local_result (odd : (2 : ResidueField R) ≠ 0) (four : finrank k B = 4)
    (sq : IsSquare (norm k α))
    (sep : (M.T.map (residue R)).charpoly.Separable)
    (f : B →ₐ[k] K) (unique : ∀ f' : B →ₐ[k] K, f' = f) :
    M.LocalResult (squareBit (f α)) :=
  ⟨M.readout odd sep f unique,M.test_iff odd four sep f unique,M.density odd four sq⟩

end Nilsson.ShaBase.Pencil.Model
end
