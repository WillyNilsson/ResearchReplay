module

public import Nilsson.FourMainCompanion
public import Nilsson.FourMainCMType

/-! # Choosing the opposite companion in Lemma det -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.Polarized

open Module CMType
open scoped ComplexConjugate Classical

variable {F V T : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    [AddCommGroup V] [Module ℚ V] [Module F V] [IsScalarTower ℚ F V]
    [FiniteDimensional ℚ F] [Algebra.IsSeparable ℚ F] [FiniteDimensional F V]
    [Fintype T]

/-- The diagonal basis and signs determine a weight-one circle on
the companion's real vector space, presented in complex coordinates
at representatives of the embedding pairs. Its positive polarization
restricts to −ψ on rational vectors. -/
theorem companion (P : Polarized ℚ F V) (S : P.Places T) :
    ∃ (s : Finset V) (e : Basis s F V),
      let a := S.coeff e
      (∀ i, phase (a i) = Complex.I ∨ phase (a i) = -Complex.I) ∧
      (∀ x, J a (J a x) = -x) ∧
      (∀ x y, form a (J a x) (J a y) = form a x y) ∧
      (∀ x, form a x x = 0) ∧ (∀ x, x ≠ 0 → 0 < form a x (J a x)) ∧
      (∀ v w, form a (S.coord e v) (S.coord e w) = -(P.ψ v w : ℝ)) ∧
      (∃ B : Submodule F (V × V), finrank F B = finrank F V ∧
        2 * finrank F B = finrank F (V × V) ∧
        ∀ x ∈ B, ∀ y ∈ B, P.herm x.1 y.1 - P.herm x.2 y.2 = 0) := by
  obtain ⟨s,e,hn,_,orth⟩ := P.diagonal
  have hc (i) : S.coeff e i ≠ 0 := by
    unfold Places.coeff
    exact (map_ne_zero (S.σ i.1)).mpr (mul_ne_zero (neg_ne_zero.mpr P.ne) (hn i.2))
  exact ⟨s,e,fun _ => signs _,square _,invariant _,alternating _ (S.imag e),
    positive _ hc (S.imag e),fun v w => (S.companion_trace e orth v w).symm,P.split⟩

end Nilsson.FourMain.Polarized

#print axioms Nilsson.FourMain.Polarized.companion
