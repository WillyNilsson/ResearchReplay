import Mathlib

/-!
The away-from-ℓ arithmetic test, in mathlib terms.
Willy Nilsson, with substantial AI assistance. Research draft. No priority claim.
-/

set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial

namespace DoubleCover

/-- A direct input for testing the Frobenius operator at a finite place away
from the coefficient prime. The tested place may be inside the exceptional set
and inertia there need not be trivial. -/
def AwayStatement : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (w r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ →
    {v : Ideal (𝓞 F) | ∃ u : Ideal (𝓞 (AlgebraicClosure F)), u.IsMaximal ∧ u.LiesOver v ∧
      ∃ g ∈ u.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite →
    (∀ v ∉ S, ∀ u : Ideal (𝓞 (AlgebraicClosure F)), u.IsMaximal → u.LiesOver v.asIdeal →
      (∀ g ∈ u.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
      ∀ g : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ u) →
        (ρ g⁻¹).val.charpoly = (P v).map j) →
    (∀ v ∉ S, ∀ i, IsIntegral ℤ ((P v).coeff i)) →
    (∀ v ∉ S, ∀ σ : E →+* ℂ, ∀ z ∈ ((P v).map σ).roots,
      ‖z‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    (∀ A : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ),
      (∀ g, ∀ x ∈ A, (ρ g).val *ᵥ x ∈ A) →
      ∃ B : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ),
        (∀ g, ∀ x ∈ B, (ρ g).val *ᵥ x ∈ B) ∧ IsCompl A B) →
    ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal →
    ∀ u : Ideal (𝓞 (AlgebraicClosure F)), u.IsMaximal → u.LiesOver v.asIdeal →
    ∀ g : Gal(AlgebraicClosure F/F),
      (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ u) →
      Module.End.IsSemisimple (ρ g⁻¹).val.mulVecLin

#print axioms DoubleCover.AwayStatement
end DoubleCover
