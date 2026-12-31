module

public import Nilsson.HodgeMain

/-!
# Numerical Lefschetz maps and strict primitive signs

The first direction is the degreewise implication (c) ⇒ (b) in Theorem
`equivalence`. In the opposite direction the numerical sign requires
a separate semidefiniteness argument. Given that sign, a lift in the
preceding *numerical* degree and injectivity in the current degree imply
strict positivity. No homological lifting assumption is used there.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

open Module LinearMap
open LinearMap (BilinForm)

/-- An isotropic vector for a semidefinite symmetric form annihilates
all vectors. Evaluate at y + t x with an explicit rational t. -/
theorem semidefinite_radical {M : Type*} [AddCommGroup M] [Module ℚ M]
    (B : BilinForm ℚ M) (hs : B.IsSymm) (hp : ∀ x, 0 ≤ B x x)
    (x : M) (hx : B x x = 0) (y : M) : B x y = 0 := by
  by_contra hn
  let t := (-1 - B y y) / (2 * B x y)
  have he : t * (2 * B x y) = -1 - B y y :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hn)
  have hz : B (y + t • x) (y + t • x) = -1 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs.eq y x, hx]
    calc
      _ = B y y + t * (2 * B x y) := by ring
      _ = -1 := by rw [he]; ring
  have h := hp (y + t • x)
  rw [hz] at h
  exact (not_lt.mpr h) neg_one_lt_zero

namespace Layer

variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    {tr : R →+ K} {L : R} {k : ℕ} (d : Layer tr L k)

def numPrevious : Numerical tr d.Z d.D →ₗ[ℚ] Numerical tr d.D d.Z :=
  (numericallyZero tr d.Z d.D).mapQ (numericallyZero tr d.D d.Z) d.previous (by
    intro x hx z hz
    change tr (L^(k+2) * x.val * z) = 0
    rw [show L^(k+2) * x.val * z = x.val * (L^(k+2) * z) by ring]
    exact hx _ (d.previous ⟨z,hz⟩).property)

theorem power_kernel_primitive {x : Numerical tr d.A d.C} (hx : d.numPower x = 0) :
    x ∈ d.M.Pn := by
  obtain ⟨a,rfl⟩ := (numericallyZero tr d.A d.C).mkQ_surjective x
  have ha : d.power a ∈ numericallyZero tr d.C d.A :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  apply (Submodule.Quotient.mk_eq_zero d.M.high).mpr
  intro z hz
  change tr (L^(k+1) * a.val * z) = 0
  rw [show L^(k+1) * a.val * z = (L^k * a.val) * (L*z) by ring]
  exact ha _ (d.lo z hz)

/-- Theorem `equivalence`, (c) ⇒ (b). Only strict rational positivity
is required. Rational intersection and finite numerical dimensions
give the needed equality of complementary dimensions. -/
theorem lefschetz_of_numerical_sign (i : ℕ) (h : RationalTests tr d.A d.C)
    [FiniteDimensional ℚ (Numerical tr d.A d.C)]
    [FiniteDimensional ℚ (Numerical tr d.C d.A)]
    (hp : ∀ x : d.M.Pn, x ≠ 0 → 0 < d.M.primitiveForm (d.B i) x x) :
    Function.Bijective d.numPower := by
  have hi : Function.Injective d.numPower := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    let y : d.M.Pn := ⟨x, d.power_kernel_primitive hx⟩
    have hy : y ≠ 0 := fun he => hn (congrArg Subtype.val he)
    have hz : d.M.primitiveForm (d.B i) y y = 0 := by
      change (-1:ℚ)^i * numericalPair tr d.A d.C x (d.numPower x) = 0
      rw [hx, map_zero, mul_zero]
    exact (hp y hy).ne' hz
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (numerical_finrank_eq _ _ _ h)).mp hi⟩

/-- Under surjectivity of the preceding *numerical* Lefschetz map
every test a admits a decomposition into a numerical primitive plus L z. -/
theorem numerical_decomposition (hs : Function.Surjective d.numPrevious) (a : d.A) :
    ∃ z : d.Z, d.M.low.mkQ (a - (⟨_,d.lo z z.property⟩ : d.A)) ∈ d.M.Pn := by
  obtain ⟨w, hw⟩ := hs (d.M.high.mkQ (d.rise a))
  obtain ⟨z, rfl⟩ := (numericallyZero tr d.Z d.D).mkQ_surjective w
  refine ⟨z, ?_⟩
  let b : d.A := ⟨_,d.lo z z.property⟩
  have he : d.rise b = d.previous z := by
    apply Subtype.ext
    change L^(k+1) * (L*z.val) = L^(k+2) * z.val
    ring
  change d.M.high.mkQ (d.rise (a - b)) = 0
  rw [map_sub, he, map_sub, sub_eq_zero]
  exact hw.symm

/-- The nondegeneracy step of (b) ⇒ (c). Numerical Lefschetz in the
two indicated degrees suffices for this step. -/
theorem numerical_nondegenerate (i : ℕ) (h : RationalTests tr d.A d.C)
    (hi : Function.Injective d.numPower) (hs : Function.Surjective d.numPrevious)
    (x : d.M.Pn) (hx : ∀ y, d.M.primitiveForm (d.B i) x y = 0) : x = 0 := by
  obtain ⟨u,hu⟩ := d.M.low.mkQ_surjective x.val
  have hp := d.M.upper_mem x u hu
  apply Subtype.ext
  change x.val = 0
  rw [← hu]
  apply hi
  refine Eq.trans ?_ (map_zero d.numPower).symm
  apply (Submodule.Quotient.mk_eq_zero (numericallyZero tr d.C d.A)).mpr
  intro a ha
  obtain ⟨z,hz⟩ := d.numerical_decomposition hs ⟨a,ha⟩
  let p : d.A := (⟨a,ha⟩ : d.A) - ⟨_,d.lo z z.property⟩
  have h0 := hx ⟨_,hz⟩
  change d.B i x.val (d.M.low.mkQ p) = 0 at h0
  rw [← hu] at h0
  have he := d.B_cast h i u p
  rw [h0, Rat.cast_zero, eq_comm] at he
  have hm := (mul_eq_zero.mp he).resolve_left (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero))
  change tr (u.val * (L^k * (a-L*z.val))) = 0 at hm
  rw [show u.val * (L^k * (a-L*z.val)) =
    (L^k * u.val) * a - (L^(k+1) * u.val) * z.val by ring, map_sub,
    show tr (L^(k+1) * u.val * z.val) = 0 from hp z z.property, sub_zero] at hm
  exact hm

/-- Strict sign once semidefiniteness is available on all numerical
primitives. The preceding decomposition and nondegeneracy use no
representatives that are required to be primitive in cohomology. -/
theorem numerical_sign_of_semidefinite (i : ℕ) (h : RationalTests tr d.A d.C)
    [FiniteDimensional ℚ (Numerical tr d.A d.C)]
    (hi : Function.Injective d.numPower) (hs : Function.Surjective d.numPrevious)
    (hp : ∀ x, 0 ≤ d.M.primitiveForm (d.B i) x x) :
    Positive (M := d.M.Pn) (d.M.primitiveForm (d.B i)) := by
  let : FiniteDimensional ℚ (d.A ⧸ d.M.low) := inferInstanceAs
    (FiniteDimensional ℚ (Numerical tr d.A d.C))
  have hsym : (d.M.primitiveForm (d.B i)).IsSymm := ⟨fun _ _ => (d.B_symmetric i).eq _ _⟩
  apply Positive.of_rational
  · exact hsym
  intro x hx
  exact (hp x).lt_of_ne fun hz => hx (d.numerical_nondegenerate i h hi hs x
    (semidefinite_radical (M := d.M.Pn) _ hsym hp x hz.symm))

end Layer
end Nilsson.Hodge

#print axioms Nilsson.Hodge.Layer.lefschetz_of_numerical_sign
#print axioms Nilsson.Hodge.Layer.numerical_nondegenerate
#print axioms Nilsson.Hodge.Layer.numerical_sign_of_semidefinite
