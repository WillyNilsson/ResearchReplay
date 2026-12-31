module

public import Nilsson.HodgeModel

/-!
# Equal dimensions in the coefficient-field span

For Proposition `span`, an injective complementary power with equal
dimensions on the coefficient spans is surjective there. This suffices
for injectivity on the rational numerical quotient by the projection
formula. No descent of a K-linear inverse to rational cycles is required.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

open Module LinearMap
open Submodule (span)

variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    [Algebra K R] {tr : R →+ K}

omit [Algebra ℚ R] [CharZero K] in
/-- Multiplication by a class between equal finite-dimensional pieces. -/
theorem onto_of_equal_spans [FiniteDimensional K R]
    (U V : Submodule K R) (a : R)
    (hmap : ∀ x ∈ U, a*x ∈ V)
    (hinj : ∀ x ∈ U, a*x = 0 → x = 0)
    (h : finrank K U = finrank K V) (b : R) (hb : b ∈ V) :
    ∃ x ∈ U, a*x = b := by
  let f : U →ₗ[K] V :=
    ((LinearMap.mul K R a).comp U.subtype).codRestrict V (fun x => hmap x x.property)
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hinj x x.property (congrArg Subtype.val hx))
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi ⟨b,hb⟩
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

omit [CharZero K] in
theorem vanishes_on_span (ht : ∀ (c : K) x, tr (c • x) = c * tr x)
    {A : Submodule ℚ R} (a : R) (h : ∀ y ∈ A, tr (a*y) = 0)
    {x : R} (hx : x ∈ span K (A : Set R)) : tr (a*x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => rw [mul_zero, map_zero]
  | add y z _ _ hy hz => rw [mul_add, map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [mul_smul_comm, ht, hy, mul_zero]

/-- Class and input conditions for an arbitrary complementary operator,
including the top Chern classes of Proposition `mix`. -/
structure SpanPower (K : Type*) [Field K] [Algebra K R]
    (A C : Submodule ℚ R) (a : R) : Prop where
  map : ∀ x ∈ A, a*x ∈ C
  injective : ∀ x ∈ span K (A : Set R), a*x = 0 → x = 0
  equal : finrank K (span K (A : Set R)) = finrank K (span K (C : Set R))

namespace SpanPower

variable {A C : Submodule ℚ R} {a : R} (p : SpanPower K A C a)

omit [CharZero K] in
theorem stable (x : R) (hx : x ∈ span K (A : Set R)) (p : SpanPower K A C a) :
    a*x ∈ span K (C : Set R) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (p.map y hy)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy

omit [CharZero K] in
include p in
theorem reflect [FiniteDimensional K R] (ht : ∀ (c : K) x, tr (c • x) = c * tr x)
    (x : R) (hx : ∀ y ∈ A, tr (a*x*y) = 0) : ∀ b ∈ C, tr (x*b) = 0 := by
  intro b hb
  obtain ⟨y,hy,rfl⟩ := onto_of_equal_spans _ _ a (fun x hx => p.stable x hx) p.injective
    p.equal b (Submodule.subset_span hb)
  rw [show x * (a*y) = a*x*y by ring]
  exact vanishes_on_span ht _ hx hy

end SpanPower

namespace Layer

variable {L : R} {k : ℕ} (d : Layer tr L k) [FiniteDimensional K R]

theorem numPower_injective_of_span (ht : ∀ (c : K) x, tr (c • x) = c * tr x)
    (p : SpanPower K d.A d.C (L^k)) : Function.Injective d.numPower := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a,rfl⟩ := (numericallyZero tr d.A d.C).mkQ_surjective x
  have ha : d.power a ∈ numericallyZero tr d.C d.A :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (p.reflect ht a ha)

theorem numPrevious_surjective_of_span (ht : ∀ (c : K) x, tr (c • x) = c * tr x)
    (hr : RationalTests tr d.Z d.D)
    (p : SpanPower K d.Z d.D (L^(k+2))) : Function.Surjective d.numPrevious := by
  let : FiniteDimensional ℚ (Numerical tr d.Z d.D) := finite_numerical _ _ _ hr ht
  let : FiniteDimensional ℚ (Numerical tr d.D d.Z) :=
    finite_numerical _ _ _ (hr.flip _ _ _) ht
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (numerical_finrank_eq _ _ _ hr)).mp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a,rfl⟩ := (numericallyZero tr d.Z d.D).mkQ_surjective x
  have ha : d.previous a ∈ numericallyZero tr d.D d.Z :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (p.reflect ht a ha)

end Layer
end Nilsson.Hodge

#print axioms Nilsson.Hodge.SpanPower.reflect
#print axioms Nilsson.Hodge.Layer.numPower_injective_of_span
#print axioms Nilsson.Hodge.Layer.numPrevious_surjective_of_span
