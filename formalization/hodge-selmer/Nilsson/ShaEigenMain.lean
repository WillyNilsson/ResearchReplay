module

public import Nilsson.ShaEigenModel

/-! The derivative-weighted test eq:evaleigen in a residual eigenline
of any compatible unimodular lattice. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil.Model
open Matrix Polynomial Algebra IsLocalRing
open scoped Classical

variable {k B R K : Type*} [Field k] [Field B] [Algebra k B]
  [CommRing R] [Field K] [Algebra R K] [Algebra k K] [IsFractionRing R K]
  {p : PowerBasis k B} {α : B} (M : Model p α R K)

omit [IsFractionRing R K] in
theorem generic_vector (a : R) (w : Fin p.dim → R) (hw : M.T *ᵥ w = a • w)
    (f : B →ₐ[k] K) (hf : f p.gen = algebraMap R K a) :
    (leftMulMatrix p.basis p.gen).map (algebraMap k K) *ᵥ (M.D *ᵥ (algebraMap R K ∘ w)) =
      f p.gen • (M.D *ᵥ (algebraMap R K ∘ w)) := by
  rw [mulVec_mulVec,← M.action,← mulVec_mulVec,map_action,hw,hf]
  have h : algebraMap R K ∘ (a • w) = algebraMap R K a • (algebraMap R K ∘ w) := by
    ext i
    exact map_mul (algebraMap R K) a (w i)
  rw [h,mulVec_smul]

omit [IsFractionRing R K] in
theorem generic_quad (w : Fin p.dim → R) :
    algebraMap R K (w ⬝ᵥ (M.G *ᵥ w)) =
      (M.D *ᵥ (algebraMap R K ∘ w)) ⬝ᵥ ((first p α).map (algebraMap k K) *ᵥ
        (M.D *ᵥ (algebraMap R K ∘ w))) := by
  rw [map_quad,M.congr,← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,
    dotProduct_comm]

variable [FiniteDimensional k B] [Algebra.IsSeparable k B]

theorem generic_test (a : R) (w : Fin p.dim → R) (ne : w ≠ 0) (hw : M.T *ᵥ w = a • w)
    (f : B →ₐ[k] K) (hf : f p.gen = algebraMap R K a)
    (hd : f (deriv p) = algebraMap R K (M.T.charpoly.derivative.eval a)) :
    IsSquare (f α) ↔
      IsSquare (algebraMap R K (M.T.charpoly.derivative.eval a * (w ⬝ᵥ (M.G *ᵥ w)))) := by
  have hn : M.D *ᵥ (algebraMap R K ∘ w) ≠ 0 := by
    intro he
    have hu := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M.D).mpr (IsUnit.mk0 _ M.iso))
    have hh := hu (he.trans (mulVec_zero _).symm)
    apply ne
    ext i
    exact IsFractionRing.injective R K ((congrFun hh i).trans (map_zero _).symm)
  rw [map_mul,M.generic_quad,← hd]
  exact square_eigen p f _ (M.generic_vector a w hw f hf) α hn

variable [HenselianLocalRing R] [IsIntegrallyClosed R]

theorem evaleigen (odd : (2 : ResidueField R) ≠ 0)
    (f : B →ₐ[k] K) (unique : ∀ f' : B →ₐ[k] K, f' = f)
    (t : ResidueField R) (ht : (M.T.map (residue R)).charpoly.IsRoot t)
    (hs : (M.T.map (residue R)).charpoly.derivative.eval t ≠ 0)
    (z : Fin p.dim → ResidueField R) (hz : z ≠ 0)
    (eig : M.T.map (residue R) *ᵥ z = t • z) :
    IsSquare (f α) ↔ IsSquare ((M.T.map (residue R)).charpoly.derivative.eval t *
      (z ⬝ᵥ (M.G.map (residue R) *ᵥ z))) := by
  obtain ⟨a,w,_,hw,ha,he,h⟩ :=
    transfer_value M.T M.G t ht hs z hz eig K odd M.adjoint M.unit
  obtain ⟨g,hg,hd⟩ := M.embedding a ha
  have ne : w ≠ 0 := by
    intro h0
    apply hz
    rw [← hw,h0]
    ext i
    exact map_zero _
  rw [unique g] at hg hd
  exact (M.generic_test a w ne he f hg hd).trans h

end Nilsson.ShaBase.Pencil.Model
end
