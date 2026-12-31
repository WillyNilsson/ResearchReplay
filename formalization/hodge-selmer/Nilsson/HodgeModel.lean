module

public import Nilsson.HodgeLefschetz
public import Nilsson.HodgeNumerical

/-!
# The numerical ring argument of Theorem `equivalence`

Only the numerical auxiliary construction is required for the sign.
The numerical ring carries the cycle spaces used by the argument and
supplies the standard product and degree compatibilities.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

open Module LinearMap

variable {R S K : Type*} [CommRing R] [CommRing S] [Algebra ℚ R]
    [Field K] [CharZero K] {tr : R →+ K} {L : R} {k : ℕ}

/-- The degreewise implication D ⇒ A in the proof of `applications`.
The actual hard Lefschetz input on cohomology is its restriction to
the lower cycle space. -/
theorem lefschetz_of_D (A C : Submodule ℚ R) (h : RationalTests tr A C)
    [FiniteDimensional ℚ (Numerical tr A C)] [FiniteDimensional ℚ (Numerical tr C A)]
    (hA : numericallyZero tr A C = ⊥) (hC : numericallyZero tr C A = ⊥)
    (f : A →ₗ[ℚ] C) (hi : Function.Injective f) : Function.Bijective f := by
  let e : A ≃ₗ[ℚ] Numerical tr A C :=
    LinearEquiv.ofBijective (numericallyZero tr A C).mkQ
      ⟨LinearMap.ker_eq_bot.mp ((Submodule.ker_mkQ _).trans hA), Submodule.mkQ_surjective _⟩
  let e' : C ≃ₗ[ℚ] Numerical tr C A :=
    LinearEquiv.ofBijective (numericallyZero tr C A).mkQ
      ⟨LinearMap.ker_eq_bot.mp ((Submodule.ker_mkQ _).trans hC), Submodule.mkQ_surjective _⟩
  let : FiniteDimensional ℚ A := Module.Finite.of_injective e.toLinearMap e.injective
  let : FiniteDimensional ℚ C := Module.Finite.of_injective e'.toLinearMap e'.injective
  have he : finrank ℚ A = finrank ℚ C :=
    e.finrank_eq.trans ((numerical_finrank_eq tr A C h).trans e'.finrank_eq.symm)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

namespace Layer

variable (d : Layer tr L k)

/-- The two relevant components of the graded numerical ring. The power
and trace identities are standard compatibilities on representatives.
There is no assumption of a lifting of numerical primitives. -/
structure NumericalModel (N : Type*) [CommRing N] [Algebra ℚ N] where
  low : (d.A ⧸ d.M.low) →ₗ[ℚ] N
  high : (d.D ⧸ d.M.high) →ₗ[ℚ] N
  H : N
  degree : N →+ K
  power : ∀ a : d.A, H^(k+1) * low (d.M.low.mkQ a) = high (d.M.high.mkQ (d.rise a))
  trace : ∀ a b : d.A,
    degree (low (d.M.low.mkQ a) * (H^k * low (d.M.low.mkQ b))) =
      tr (a.val * (L^k * b.val))

namespace NumericalModel

variable {d} {N : Type*} [CommRing N] [Algebra ℚ N] (m : d.NumericalModel N)

/-- The negative-square contradiction on a numerical ring applies to
every numerical primitive, even when its obstruction to lifting is nonzero. -/
theorem semidefinite_from_bundles
    (i : ℕ) (hi : 0 < i) (h : RationalTests tr d.A d.C)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (base : SignProductData N S K (Set.range m.low) ⊤ m.degree m.H i k)
    (hbase : base.Realized) (x : d.M.Pn) :
    0 ≤ d.M.primitiveForm (d.B i) x x := by
  obtain ⟨a,ha⟩ := d.M.low.mkQ_surjective x.val
  have hp : m.H^(k+1) * m.low (d.M.low.mkQ a) = 0 := by
    rw [m.power, show d.M.high.mkQ (d.rise a) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr (d.M.upper_mem x a ha), map_zero]
  obtain ⟨q,hq⟩ := h a a.property _ (d.cup a a.property)
  have hs := (base.certify hbase).rational hi roots _ ⟨_,rfl⟩ hp (by trivial) q
    ((m.trace a a).trans hq)
  change 0 ≤ d.B i x.val x.val
  rw [← ha, d.B_mk, hq, rationalPart_cast]
  exact hs

/-- Degreewise (b) ⇔ (c) with the numerical auxiliary geometry and the
preceding numerical surjection explicit. The implication from positivity
to hard Lefschetz alone has neither of these extra hypotheses. -/
theorem lefschetz_iff_sign_from_bundles
    (i : ℕ) (hi : 0 < i) (h : RationalTests tr d.A d.C)
    [FiniteDimensional ℚ (Numerical tr d.A d.C)]
    [FiniteDimensional ℚ (Numerical tr d.C d.A)]
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (base : SignProductData N S K (Set.range m.low) ⊤ m.degree m.H i k)
    (hbase : base.Realized) (hs : Function.Surjective d.numPrevious) :
    Function.Bijective d.numPower ↔ Positive (M := d.M.Pn) (d.M.primitiveForm (d.B i)) :=
  ⟨fun hb => d.numerical_sign_of_semidefinite i h hb.1 hs
    (m.semidefinite_from_bundles i hi h roots base hbase),
   fun hp => d.lefschetz_of_numerical_sign i h hp.rational⟩

end NumericalModel
end Layer
end Nilsson.Hodge

#print axioms Nilsson.Hodge.lefschetz_of_D
#print axioms Nilsson.Hodge.Layer.NumericalModel.semidefinite_from_bundles
#print axioms Nilsson.Hodge.Layer.NumericalModel.lefschetz_iff_sign_from_bundles
