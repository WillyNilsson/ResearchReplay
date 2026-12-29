import Challenge

/-!
One local family common to all geometric representations with matching
good Frobenius polynomials. Conditional on the imported statements.
Willy Nilsson with substantial AI assistance. Research draft. No priority claim.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
open NumberField IsDedekindDomain Matrix Filter
open MainClauses.ArithmeticGeometry

namespace MatrixCompatibility

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime]
    (ι : PadicAlgCl ℓ ≃+* ℂ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))

def Common : Prop :=
  ∃ P : ∀ v : HeightOneSpectrum (𝓞 F), LocalCorrespondence.WD (LocalCorrespondence.lf v) r,
    ∀ (ℓ' : ℕ) [Fact ℓ'.Prime] (ι' : PadicAlgCl ℓ' ≃+* ℂ)
      (ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ')),
    Model.Geometric ρ' →
    (∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ u : Ideal (𝓞 (AlgebraicClosure F)),
      u.IsMaximal → u.LiesOver v.asIdeal → ∀ g : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ u) →
        (ρ' g⁻¹).val.charpoly.map ι'.toRingHom = (ρ g⁻¹).val.charpoly.map ι.toRingHom) →
    ∀ v : HeightOneSpectrum (𝓞 F),
      (∃ V, Place.IsWeilDeligneAt ρ' v V) ∧ ∀ V, Place.IsWeilDeligneAt ρ' v V →
        (IsSemisimple ρ' → V.IsoAfter ι'.toRingHom 1 (P v)) ∧
        ∀ w : ℤ, Field.IsPure ι' ρ' w → V.Semisimplifies ι'.toRingHom (P v) ∧
          ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 →
            ReciprocityAllWeights.WeightMonodromy₂.IsPure
              (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal) w

theorem commonOfClauses (rec : LocalCorrespondence.Rec)
    (existence : Field.GeometricRepresentations rec F)
    (compatibility : Place.Compatibility rec F)
    (hρ : Model.Geometric ρ) : Common ι ρ := by
  obtain ⟨ψ, hψ, _, hmatch⟩ := (existence ℓ r ι ρ hρ).1
  have hm : Model.Matching ι ρ ψ :=
    (hmatch ψ hψ).2 ⟨fun v => ⟨1, by simp, fun w => by simp⟩,
      fun τ => ⟨Representation.Equiv.refl _⟩⟩
  obtain ⟨b, hb, he⟩ := hm
  refine ⟨ψ.fin, ?_⟩
  intro ℓ' _ ι' ρ' hρ' good v
  have hm' : Model.Matching ι' ρ' ψ := by
    refine ⟨b, hb, ?_⟩
    filter_upwards [good, he] with v hchar hroot
    intro u hu hov g hg
    rw [hchar u hu hov g hg]
    exact hroot u hu hov g hg
  have hc := compatibility ℓ' r ι' ρ' ψ hρ' hψ hm'
  exact ⟨(hc.character v).1, fun V hV =>
    ⟨fun hs => hc.semisimple hs v V hV, fun w hw => (hc.pure w hw).1 v V hV⟩⟩

theorem common (hρ : Model.Geometric ρ) : Common ι ρ := by
  obtain ⟨a, ε, rec, hd⟩ := Results.words.2.1.2.2.1
  have h := (Results.galois_to_automorphic a ε rec hd F).1
  exact commonOfClauses ι ρ rec h.1 h.2.1 hρ

#print axioms MatrixCompatibility.commonOfClauses
#print axioms MatrixCompatibility.common
end MatrixCompatibility
