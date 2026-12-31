module

public import Nilsson.HodgeMix

/-!
# Middle signs on the projective covers and strictness of the mixed sign

Connect the two middle tests to Theorem `main` and the numerical pairing
of Proposition `span`. Work in the numerical ring for strictness. The two
complementary maps are multiplication by Ω and by L²Ω, respectively.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge.Mixed

open LinearMap (BilinForm)
open Module

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {tr : R →+ ℚ} {L Ω Θ x : R} {t : ℚ} {s : ℕ}

namespace Bundle

variable {S : Type*} [CommRing S] [Algebra ℚ S]
    {K : Type*} [Field K] [CharZero K] {i : ℕ}
    (middle : AddSubgroup S) (u₀ : S) (integral : S →+ ℚ)

/-- The projective middle sign from Theorem `main` in the homological ring. -/
theorem of_main {τ : S →+ K} (d : Layer τ u₀ 0) (h : d.Main (i+s))
    (hmid : ∀ y ∈ middle, y ∈ d.A)
    (htr : ∀ y ∈ middle, integral (y*y) = rationalPart K (τ (y*y))) :
    ∀ y ∈ middle, u₀*y = 0 → 0 ≤ (-1:ℚ)^(i+s) * integral (y*y) := by
  intro y hy hp
  let a : d.A := ⟨y,hmid y hy⟩
  have ha : a ∈ d.M.Ph := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change u₀^1*y = 0
    rwa [pow_one]
  have hs := h.semidefinite ⟨a,ha⟩
  rw [htr y hy]
  rw [d.Q_apply, pow_zero, one_mul] at hs
  exact hs

/-- The projective middle sign from the strict sign on the numerical
primitive space. Faithfulness of the upper graded map identifies the
equation in the numerical ring with primitivity on that quotient. -/
theorem of_numerical {C : Type*} [CommRing C] [Algebra ℚ C]
    {τ : C →+ K} {u : C} {d : Layer τ u 0}
    (m : d.NumericalModel S)
    (h : Positive (M := d.M.Pn) (d.M.primitiveForm (d.B (i+s))))
    (hu : m.H = u₀) (hh : Function.Injective m.high)
    (hmid : ∀ y ∈ middle, y ∈ Set.range m.low)
    (htr : ∀ y ∈ middle, integral (y*y) = rationalPart K (m.degree (y*y))) :
    ∀ y ∈ middle, u₀*y = 0 → 0 ≤ (-1:ℚ)^(i+s) * integral (y*y) := by
  intro y hy hp
  obtain ⟨q,hq⟩ := hmid y hy
  obtain ⟨a,rfl⟩ := d.M.low.mkQ_surjective q
  have ha : d.M.low.mkQ a ∈ d.M.Pn := by
    apply hh
    change m.high (d.M.high.mkQ (d.rise a)) = m.high 0
    rw [← m.power, map_zero, hu, pow_one, hq, hp]
  let p : d.M.Pn := ⟨_,ha⟩
  have hs : 0 ≤ d.M.primitiveForm (d.B (i+s)) p p := by
    by_cases hz : p = 0
    · rw [hz, map_zero]
    exact (h.rational p hz).le
  have ht := m.trace a a
  rw [pow_zero, one_mul, hq] at ht
  rw [htr y hy, ht]
  exact hs

end Bundle

/-- The four specified graded pieces of the numerical ring. Separation
by A is the defining property of numerical equivalence in the complementary
degree. -/
structure Slice (tr : R →+ ℚ) (L Ω : R) where
  A : Submodule ℚ R
  C : Submodule ℚ R
  Z : Submodule ℚ R
  D : Submodule ℚ R
  lo : ∀ z ∈ Z, L*z ∈ A
  cup : ∀ a ∈ A, Ω*a ∈ C
  hi : ∀ c ∈ C, L*c ∈ D
  separate : ∀ c ∈ C, (∀ a ∈ A, tr (a*c) = 0) → c = 0

namespace Slice

variable (d : Slice tr L Ω)

def primitive : Submodule ℚ R :=
  d.A ⊓ LinearMap.ker (LinearMap.mul ℚ R (L*Ω))

def form (i : ℕ) : BilinForm ℚ d.primitive :=
  (-1:ℚ)^i • (((LinearMap.mul ℚ R).compl₁₂ d.primitive.subtype
    ((LinearMap.mul ℚ R Ω).comp d.primitive.subtype)).compr₂ tr.toRatLinearMap)

theorem form_apply (i : ℕ) (x y : d.primitive) :
    d.form i x y = (-1:ℚ)^i * tr (x.val * (Ω*y.val)) := rfl

theorem form_symmetric (i : ℕ) : (d.form i).IsSymm := by
  constructor
  intro x y
  rw [d.form_apply, d.form_apply, show x.val * (Ω*y.val) = y.val * (Ω*x.val) by ring]

def Injective : Prop := ∀ a ∈ d.A, Ω*a = 0 → a = 0

def Previous : Prop := ∀ w ∈ d.D, ∃ z ∈ d.Z, L^2*Ω*z = w

/-- Decompose every test into a mixed primitive and a multiple of L. -/
theorem decompose (hs : d.Previous) (a : R) (ha : a ∈ d.A) :
    ∃ z ∈ d.Z, a - L*z ∈ d.primitive := by
  obtain ⟨z,hz,he⟩ := hs _ (d.hi _ (d.cup _ ha))
  refine ⟨z,hz,d.A.sub_mem ha (d.lo z hz),?_⟩
  change L*Ω*(a-L*z) = 0
  rw [show L*Ω*(a-L*z) = L*(Ω*a) - L^2*Ω*z by ring, he, sub_self]

theorem nondegenerate (i : ℕ) (hi : d.Injective) (hs : d.Previous)
    (x : d.primitive) (hx : ∀ y, d.form i x y = 0) : x = 0 := by
  apply Subtype.ext
  apply hi _ x.property.1
  apply d.separate _ (d.cup _ x.property.1)
  intro a ha
  obtain ⟨z,_,hp⟩ := d.decompose hs a ha
  have he := hx ⟨_,hp⟩
  rw [d.form_apply] at he
  have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero))
  change tr (x.val * (Ω * (a-L*z))) = 0 at hz
  rw [show x.val * (Ω * (a-L*z)) = a*(Ω*x.val) - L*Ω*x.val*z by ring,
    show L*Ω*x.val = 0 from x.property.2, zero_mul, sub_zero] at hz
  exact hz

/-- Strict numerical sign in Proposition `mix`, including real extension,
once the two complementary maps are injective and surjective as needed. -/
theorem positive [FiniteDimensional ℚ d.A] (Θ : R) (i s p : ℕ) (hp : 0 < p)
    (hi : d.Injective) (hs : d.Previous)
    (covers : ∀ x : d.primitive, ∀ q : ℕ, 0 < q → Nat.Coprime p q →
      ∃ B : Bundle tr L Ω Θ x.val (q:ℚ)⁻¹ s, B.MiddleSign i) :
    Positive (M := d.primitive) (d.form i) := by
  let incl : d.primitive →ₗ[ℚ] d.A := Submodule.inclusion inf_le_left
  let : FiniteDimensional ℚ d.primitive :=
    Module.Finite.of_injective incl (fun _ _ h => Subtype.ext (congrArg (fun z : d.A => z.val) h))
  have hsemi (x : d.primitive) : 0 ≤ d.form i x x :=
    nonnegative tr L Ω Θ x.val i s p hp x.property.2 (covers x)
  apply Positive.of_rational
  · exact d.form_symmetric i
  intro x hx
  exact (hsemi x).lt_of_ne fun hz => hx (d.nondegenerate i hi hs x
    (semidefinite_radical (M := d.primitive) _ (d.form_symmetric i) hsemi x hz.symm))

end Slice
end Nilsson.Hodge.Mixed

#print axioms Nilsson.Hodge.Mixed.Bundle.of_main
#print axioms Nilsson.Hodge.Mixed.Bundle.of_numerical
#print axioms Nilsson.Hodge.Mixed.Slice.positive
