module

public import Nilsson.HodgeLayer

/-!
# Signs on primitive spaces and numerical quotients

Package the rational formula, semidefiniteness, equality of radicals and
the real positive definite forms. The positive definite domain is the
image of the primitive space. Corollary `cor` identifies that image with
the whole numerical primitive space under either lifting hypothesis.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

abbrev PrimitiveMap.PrimitiveQuotient {A D : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup D] [Module ℚ D] (m : PrimitiveMap A D) := m.Ph ⧸ LinearMap.ker m.project

namespace Layer

open Module LinearMap
open LinearMap (BilinForm)

variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    {tr : R →+ K} {L : R} {k : ℕ} (d : Layer tr L k)

/-- All conclusions of Theorem `main` for the specified spaces. -/
structure Main (i : ℕ) : Prop where
  tests : RationalTests tr d.A d.C
  finite : FiniteDimensional ℚ (Numerical tr d.A d.C)
  formula : ∀ x y : d.M.Ph, (d.Q i x y : K) =
    (-1:K)^i * tr (x.val.val * (L^k * y.val.val))
  symmetric : (d.Q i).IsSymm
  semidefinite : ∀ x, 0 ≤ d.Q i x x
  isotropic : ∀ x, d.Q i x x = 0 ↔ d.M.project x = 0
  radical : LinearMap.ker (d.Q i) = LinearMap.ker d.M.project
  image : Positive (M := LinearMap.range d.M.project) (d.M.imageForm (d.B i))
  quotient : Positive (M := d.M.PrimitiveQuotient) (d.M.quotientForm (d.B i))

theorem main_of_diagonal (i : ℕ) (h : RationalTests tr d.A d.C)
    (hf : FiniteDimensional ℚ (Numerical tr d.A d.C))
    (hs : ∀ x, 0 ≤ d.Q i x x)
    (he : ∀ x, d.Q i x x = 0 → d.M.project x = 0) : d.Main i := by
  let : FiniteDimensional ℚ (d.A ⧸ d.M.low) := hf
  have hz (x : d.M.Ph) (hx : d.M.project x = 0) : d.Q i x = 0 := by
    apply LinearMap.ext
    intro y
    change d.M.primitiveForm (d.B i) (d.M.project x) (d.M.project y) = 0
    rw [hx, map_zero]
    rfl
  have hp := d.M.positive_image (d.B i) (d.B_symmetric i) (fun x hx =>
    (hs x).lt_of_ne (fun heq => hx (he x heq.symm)))
  refine ⟨h, hf, fun x y => d.B_cast h i x.val y.val, ?_, hs,
    fun x => ⟨he x, fun hx => LinearMap.congr_fun (hz x hx) x⟩, ?_, hp,
    d.M.positive_quotient (d.B i) hp⟩
  · exact ⟨fun x y => (d.B_symmetric i).eq (d.M.low.mkQ x.val) (d.M.low.mkQ y.val)⟩
  · ext x
    exact ⟨fun hx => he x (LinearMap.congr_fun hx x), hz x⟩

variable {d} {i : ℕ}

/-- The quotient really uses the radical of the primitive form. -/
theorem Main.quotient_apply (x y : d.M.Ph) :
    d.M.quotientForm (d.B i) (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      d.Q i x y := rfl

/-- Corollary `cor`, including the real scalar extension. -/
theorem Main.cor (m : d.Main i) (hlift : d.weakA ∨ d.faithfulImage) :
    Positive (M := d.M.Pn) (d.M.primitiveForm (d.B i)) := by
  let : FiniteDimensional ℚ (d.A ⧸ d.M.low) := m.finite
  exact d.M.positive_all (d.B i) m.image (d.B_symmetric i) (d.lift hlift)

theorem Main.of_upper_D (m : d.Main i) (h : d.M.high = ⊥) :
    Positive (M := d.M.Pn) (d.M.primitiveForm (d.B i)) :=
  m.cor (Or.inr (d.faithful_of_D h))

/-- The homological sign of `applications` (ii) only needs D in the
current codimension because the radical was already identified. -/
theorem Main.homological (m : d.Main i) (h : d.M.low = ⊥) :
    Positive (M := d.M.Ph) (d.Q i) := by
  let : FiniteDimensional ℚ (d.A ⧸ d.M.low) := m.finite
  have hinj := d.M.injective_of_faithful h
  let : FiniteDimensional ℚ d.M.Ph := Module.Finite.of_injective d.M.project hinj
  apply Positive.of_rational
  · exact m.symmetric
  intro x hx
  exact (m.semidefinite x).lt_of_ne fun hz =>
    hx (hinj (((m.isotropic x).mp hz.symm).trans (map_zero _).symm))

/-- Without lifting assumptions the strict sign applies on the kernel of
the obstruction. -/
theorem Main.obstruction_kernel (m : d.Main i) :
    Positive (M := LinearMap.ker d.M.obstruction)
      ((d.M.primitiveForm (d.B i)).comp (LinearMap.ker d.M.obstruction).subtype
        (LinearMap.ker d.M.obstruction).subtype) := by
  rw [d.M.exact_obstruction]
  exact m.image

end Layer
end Nilsson.Hodge

#print axioms Nilsson.Hodge.Layer.main_of_diagonal
#print axioms Nilsson.Hodge.Layer.Main.cor
#print axioms Nilsson.Hodge.Layer.Main.homological
#print axioms Nilsson.Hodge.Layer.Main.obstruction_kernel
