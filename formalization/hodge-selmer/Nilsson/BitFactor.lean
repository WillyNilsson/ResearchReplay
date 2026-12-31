module

public import Nilsson.BitLattice
public import Nilsson.BitDensity
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! A unique simple root gives the exact quartic factorization.
Thus the arithmetic readout agrees with the counted matrix test. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil.Model
open Matrix Polynomial Module Algebra IsLocalRing
open scoped Classical

theorem factor {κ : Type*} [Field κ] (g : κ[X]) (mon : g.Monic) (deg : g.natDegree = 4)
    (t : κ) (ht : g.IsRoot t) (one : ∀ s, g.IsRoot s → s = t)
    (simple : g.derivative.eval t ≠ 0) :
    ∃ p : κ[X], p.Monic ∧ Irreducible p ∧ p.natDegree = 3 ∧ g = (X-C t)*p := by
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr ht
  have hm := (monic_X_sub_C t).of_mul_monic_left (hp ▸ mon)
  have he : p.natDegree = 3 := by
    rw [hp,natDegree_mul (monic_X_sub_C t).ne_zero hm.ne_zero,natDegree_X_sub_C] at deg
    omega
  refine ⟨p,hm,irreducible_of_degree_le_three_of_not_isRoot (by simp [he]) ?_,he,hp⟩
  intro s hs
  have hst := one s (by simp [hp,IsRoot,hs.eq_zero])
  subst s
  apply simple
  simp [hp,derivative_mul,hs.eq_zero]

variable {k B R K : Type*} [Field k] [Field B] [Algebra k B]
  [CommRing R] [Field K] [Algebra R K] [Algebra k K] [IsFractionRing R K]
  [HenselianLocalRing R] [IsIntegrallyClosed R]
  {p : PowerBasis k B} {α : B} (M : Model p α R K)
  [FiniteDimensional k B] [Algebra.IsSeparable k B]

theorem test_iff (odd : (2 : ResidueField R) ≠ 0) (four : finrank k B = 4)
    (sep : (M.T.map (residue R)).charpoly.Separable)
    (f : B →ₐ[k] K) (unique : ∀ f' : B →ₐ[k] K, f' = f) :
    Bit.matrixTest (M.G.map (residue R)) (M.H.map (residue R)) ↔ squareBit (f α) = 0 := by
  obtain ⟨t,ht,one,⟨z,hz,he⟩,read⟩ := M.readout odd sep f unique
  have hd : (M.T.map (residue R)).charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,← p.finrank,four]
  obtain ⟨c,mon,irr,deg,hc⟩ := factor _ (Matrix.charpoly_monic _) hd t ht one
    (simple_of_separable _ sep t ht)
  rw [Bit.matrixTest,M.operator]
  constructor
  · rintro ⟨_,u,d,_,_,_,hu,w,hw,eig,h⟩
    have hut := one u (by simp [hu,IsRoot])
    subst u
    rw [← (read w hw eig).2]
    exact ite_eq_left h
  intro h
  refine ⟨M.H_symmetric.map _,t,c,mon,irr,deg,hc,z,hz,he,?_⟩
  have hh := (read z hz he).2.trans h
  unfold squareBit residual at hh
  split at hh
  · assumption
  exact False.elim (one_ne_zero hh)

end Nilsson.ShaBase.Pencil.Model
end
