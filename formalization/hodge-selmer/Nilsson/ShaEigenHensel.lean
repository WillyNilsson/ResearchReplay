module

public import Nilsson.ShaEigenField
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! A unit in a Henselian integrally closed local domain of odd
residue characteristic is a square in the fraction field exactly
when its reduction is a square. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil
open Polynomial IsLocalRing

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

theorem root_lift (g : R[X]) (hg : g.Monic) (t : ResidueField R)
    (ht : (g.map (residue R)).IsRoot t)
    (simple : (g.map (residue R)).derivative.eval t ≠ 0) :
    ∃ a : R, g.IsRoot a ∧ residue R a = t := by
  have H := ((HenselianLocalRing.TFAE R).out 1 2).mp (inferInstance : HenselianLocalRing R)
  apply H g hg t
  · rw [aeval_def,ResidueField.algebraMap_eq,eval₂_eq_eval_map]
    exact ht
  rw [aeval_def,ResidueField.algebraMap_eq,eval₂_eq_eval_map,← derivative_map]
  exact simple

theorem square_lift (odd : (2 : ResidueField R) ≠ 0) (a : R)
    (ne : residue R a ≠ 0) (sq : IsSquare (residue R a)) : IsSquare a := by
  obtain ⟨z,hz⟩ := sq
  have nz : z ≠ 0 := left_ne_zero_of_mul (hz ▸ ne : z*z ≠ 0)
  let g : R[X] := X ^ 2 - C a
  have ht : (g.map (residue R)).IsRoot z := by
    simp [g,IsRoot,hz,pow_two]
  have hs : (g.map (residue R)).derivative.eval z ≠ 0 := by
    simpa [g,one_add_one_eq_two] using mul_ne_zero odd nz
  obtain ⟨b,hb,_⟩ := root_lift g (monic_X_pow_sub_C _ (by decide)) z ht hs
  refine ⟨b,?_⟩
  symm
  simpa [g,IsRoot,pow_two,sub_eq_zero] using hb

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R]

theorem square_residue (odd : (2 : ResidueField R) ≠ 0) (a : R) (ne : residue R a ≠ 0) :
    IsSquare (algebraMap R K a) ↔ IsSquare (residue R a) := by
  constructor
  · rintro ⟨w,hw⟩
    have hi : IsIntegral R (w^2) := by
      rw [pow_two,← hw]
      exact isIntegral_algebraMap
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide) hi
    have he : a = z*z := IsFractionRing.injective R K (by rw [hw,map_mul,hz])
    exact ⟨residue R z,by rw [he,map_mul]⟩
  intro h
  obtain ⟨z,hz⟩ := square_lift odd a ne h
  exact ⟨algebraMap R K z,by rw [hz,map_mul]⟩

end Nilsson.ShaBase.Pencil
end
