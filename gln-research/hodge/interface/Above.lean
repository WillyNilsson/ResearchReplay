import Challenge
import Parts

/-!
Semisimplicity over the original local field, at the coefficient prime.
Willy Nilsson, with substantial AI assistance. Research draft. No priority claim.

This file tests an implication against the GLn specifications. Its default
Challenge import contains placeholders. See the accompanying note for the
relation with the classical period rings.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix Polynomial
open MainClauses.ArithmeticGeometry PadicHodge TensorProduct

namespace DoubleCover
variable {p r : ℕ} [Fact p.Prime] {K M : PadicCoeffField p}
  {R : Γ p → GL (Fin r) (Qp p)}

/-- Enough independent scalar components to exhaust the semistable periods.
Only one primitive unramified scalar is needed. -/
theorem period_parts (rings : Ring.Rings) (periods : Ring.Functors)
    (rep : Ring.IsRep K R) (split : Ring.IsSplitting K R M)
    (U : Module.End (Qp p) (Fin r → Qp p ⊗[ℤ_[p]] Bst p))
    (T : Module.End (Qp p) (Fin r → Qp p)) (hT : T.IsSemisimple)
    (h : ∀ τ : Γ p, ∃ b : (Fin r → Qp p) →ₗ[Qp p] Fin r → Qp p ⊗[ℤ_[p]] Bst p,
      Function.Injective b ∧ LinearMap.range b = Ring.stPart M R τ ∧
        ∀ x, U (b x) = b (T x)) :
    ∃ P : (Qp p)[X], Squarefree P ∧ Ring.FontaineDst M R ≤ LinearMap.ker (aeval U P) := by
  have : FiniteDimensional ℚ_[p] M := split.finite
  have hle : Ring.unramifiedPart M ≤ M := inf_le_left
  have : FiniteDimensional ℚ_[p] (Ring.unramifiedPart M) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have incl := IntermediateField.fixingSubgroup_le split.le
  have repM : Ring.IsRep M R :=
    ⟨split.finite, fun a ha b hb => rep.mul a (incl ha) b (incl hb),
      rep.continuous.mono incl⟩
  have adm := (periods p r M R repM).1
  have : FiniteDimensional (Qp p) (Ring.FontaineDst M R) := adm.finite.2.1
  obtain ⟨a, ha, τ, hτ⟩ := separator (Ring.unramifiedPart M)
  obtain ⟨_, _, laws, _, constants, _⟩ := rings p
  obtain ⟨u, hu⟩ := (constants.semistable M split.finite).2 a ha
  let c := Ring.crisToSt p u
  have hc : Ring.semistableRingToDeRhamRing p c = W.fZ p a :=
    (laws.toDeRham_cris.2 u).trans hu
  let S : Module.End (Qp p) (Fin r → Qp p ⊗[ℤ_[p]] Bst p) :=
    (LinearMap.lsmul (Qp p ⊗[ℤ_[p]] Bst p) (Fin r → Qp p ⊗[ℤ_[p]] Bst p)
      ((1 : Qp p) ⊗ₜ[ℤ_[p]] c)).restrictScalars (Qp p)
  choose b hinj hr hact using h
  refine assemble (Ring.FontaineDst M R) ?_ S U T hT (fun i => τ i a) hτ
    (fun i => b (τ i)) (fun i => hinj (τ i)) ?_ ?_ (fun i => hact (τ i))
  · simpa only [Module.finrank_pi, Fintype.card_fin] using adm.le.1
  · intro i
    rw [hr]
    exact inf_le_left
  · intro i
    rw [hr]
    refine le_trans inf_le_right (Submodule.span_le.mpr ?_)
    intro d hd
    exact Module.End.mem_eigenspace_iff.mpr (hd a (hle ha) c hc)

/-- The corrected action is ordinary Frobenius on the original invariants. -/
theorem descend (periods : Ring.Functors) (rep : Ring.IsRep K R)
    (split : Ring.IsSplitting K R M) {g : Γ p} (hg : g ∈ K.fixingSubgroup)
    (n : ℕ)
    (h : ∃ P : (Qp p)[X], Squarefree P ∧ Ring.FontaineDst M R ≤ LinearMap.ker
      (aeval ((Ring.semistableFrobenius p (Qp p) r ^ n) ∘ₗ Ring.diagonalAction σS R g) P)) :
    let F := Ring.semistableFrobenius p (Qp p) r ^ n
    ∃ hF : ∀ x ∈ Ring.FontaineDst K R, F x ∈ Ring.FontaineDst K R,
      Module.End.IsSemisimple (F.restrict hF) := by
  have adm := (periods p r K R rep).1
  have stable : ∀ x ∈ Ring.FontaineDst K R,
      (Ring.semistableFrobenius p (Qp p) r ^ n) x ∈ Ring.FontaineDst K R := by
    intro x hx
    clear h
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact adm.isocrystal.2.1.le ⟨_, ih, rfl⟩
  refine ⟨stable, restrict_semisimple h ?_ _ stable ?_⟩
  · intro x hx
    simp only [Ring.FontaineDst, Ring.D, Submodule.mem_iInf] at hx ⊢
    exact fun g' hg' => hx g' (IntermediateField.fixingSubgroup_le split.le hg')
  · intro x hx
    simp only [Ring.FontaineDst, Ring.D, Submodule.mem_iInf] at hx
    have fixed : Ring.diagonalAction σS R g x = x := hx g hg
    rw [LinearMap.comp_apply, fixed]

/-- On constant polynomials the two period Frobenius maps agree. -/
theorem compat_phi (p : ℕ) [Fact p.Prime] (r : ℕ)
    (x : Fin r → Qp p ⊗[ℤ_[p]] Bcris p) :
    Ring.semistableFrobenius p (Qp p) r
      (Ring.onPeriods (Qp p) r (Ring.crisToSt p).toLinearMap x) =
    Ring.onPeriods (Qp p) r (Ring.crisToSt p).toLinearMap
      (Ring.onPeriods (Qp p) r (φB (p := p)).toLinearMap x) := by
  have eq (z : Bcris p) : φS (Ring.crisToSt p z) = Ring.crisToSt p (φB z) := by
    change Polynomial.eval₂ _ _ (Polynomial.C z) = _
    rw [Polynomial.eval₂_C]
    rfl
  funext i
  change (φS (p := p)).toLinearMap.baseChange (Qp p)
    ((Ring.crisToSt p).toLinearMap.baseChange (Qp p) (x i)) =
    (Ring.crisToSt p).toLinearMap.baseChange (Qp p)
      ((φB (p := p)).toLinearMap.baseChange (Qp p) (x i))
  induction (x i) using TensorProduct.inductionOn with
  | tmul a z => simp only [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, eq]
  | add y z hy hz => simp only [map_add, hy, hz]

theorem crystalline_part (periods : Ring.Functors) (rep : Ring.IsRep K R)
    (n : ℕ)
    (h : let F := Ring.semistableFrobenius p (Qp p) r ^ n
         ∃ hF : ∀ x ∈ Ring.FontaineDst K R, F x ∈ Ring.FontaineDst K R,
           Module.End.IsSemisimple (F.restrict hF)) :
    let B := Ring.onPeriods (Qp p) r (φB (p := p)).toLinearMap ^ n
    ∃ hb : ∀ x ∈ Ring.Dcris K R, B x ∈ Ring.Dcris K R,
      Module.End.IsSemisimple (B.restrict hb) := by
  have adm := (periods p r K R rep).1
  have : FiniteDimensional (Qp p) (Ring.FontaineDst K R) := adm.finite.2.1
  exact descend_periods _ adm.cris_eq.1 _ _ _ (compat_phi p r)
    (fun x hx => adm.isocrystal.2.1.le ⟨x, hx, rfl⟩) adm.cris_eq.2
    (p : Qp p) adm.isocrystal.2.2.2.1 n h

/-- Semisimplicity of the actual residue-degree power on all crystalline periods. -/
def AboveStatement : Prop :=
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
    ∀ (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (K : PadicCoeffField ℓ)
      (R : Γ ℓ → GL (Fin r) (Qp ℓ)), Ring.IsLocal ρ e K R →
    let f := Module.finrank ℚ_[ℓ] (Ring.unramifiedPart K)
    let A := Ring.Dcris K R
    let B := Ring.onPeriods (Qp ℓ) r (φB (p := ℓ)).toLinearMap ^ f
    ∃ hb : ∀ x ∈ A, B x ∈ A, Module.End.IsSemisimple (B.restrict hb)

theorem aboveOfClauses
    (arithmetic : GlobalDeRham.ArithmeticRepresentationsAreDeRham)
    (weights : ∀ (F : Type) [Field F] [NumberField F],
      DescentOverNumberFields.WeightMonodromy F
        DescentOverNumberFields.AtEveryPlace)
    (rings : Ring.Rings) (periods : Ring.Functors) :
    AboveStatement := by
  intro F E _ _ _ _ ℓ _ j w r ρ S P hc hram hpoly hint hpure hss e K R hK
  have hd := arithmetic F E ℓ j w r ρ S P hc hpoly hint hpure hss
  have hgeom : Model.Geometric ρ := ⟨hc, hram, hd⟩
  have hlocal := ((weights F).geometric ℓ r ρ hgeom).2 hss
  obtain ⟨hrep, _, ⟨D, N, hD⟩, ⟨g, hg, deg⟩, h⟩ := hlocal.2 e K R hK
  have hchoices := (periods ℓ r K R hrep).2.2.1
  have hssg := h D N hD g hg deg
  obtain ⟨M, τ₀, b₀, hM, h₀⟩ := hD
  refine crystalline_part periods hrep _ ?_
  refine descend periods hrep hM hg _ (period_parts rings periods hrep hM
    _ (D g).mulVecLin hssg ?_)
  intro τ
  obtain ⟨b, hb⟩ := hchoices.choices D N ⟨M, τ₀, b₀, hM, h₀⟩ M τ hM
  refine ⟨b, hb.injective, hb.range_eq, ?_⟩
  intro x
  simpa only [LinearMap.comp_apply, pow_zero, Module.End.one_apply, Matrix.mulVecLin_apply]
    using hb.weil_eq g hg 0 _ deg x

theorem above : AboveStatement :=
  aboveOfClauses Results.arithmetic_representations_de_rham.1
    Results.weight_monodromy_theorem.2.2.2 Results.periodRings.1 Results.periodRings.2

#print axioms DoubleCover.period_parts
#print axioms DoubleCover.descend
#print axioms DoubleCover.crystalline_part
#print axioms DoubleCover.aboveOfClauses
#print axioms DoubleCover.above
end DoubleCover
