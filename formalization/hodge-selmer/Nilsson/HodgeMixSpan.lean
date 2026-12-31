module

public import Nilsson.HodgeMixSign

/-!
# Complementary top Chern maps on numerical pieces

The projective relation and middle hard Lefschetz give top Chern
injectivity on the coefficient span. The dimension argument then
reflects numerical triviality. This supplies both complementary maps
for the strict mixed primitive sign.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge.Mixed

open Module
open Submodule (span)

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {tr : R →+ ℚ} {L Ω : R} {K V : Type*} [Field K] [CharZero K]
    [CommRing V] [Algebra ℚ V] [Algebra K V] [FiniteDimensional K V] {τ : V →+ K}

/-- The identifications of two numerical graded pieces with the
quotients of rational cycles. The top class a acts by ω in the
numerical ring. -/
structure Reduction (τ : V →+ K) (A C : Submodule ℚ R) (ω : R) (D r : ℕ) where
  linear : ∀ (c : K) x, τ (c • x) = c * τ x
  X : Submodule ℚ V
  Y : Submodule ℚ V
  tests : RationalTests τ X Y
  low : Numerical τ X Y ≃ₗ[ℚ] A
  high : Numerical τ Y X ≃ₗ[ℚ] C
  a : V
  map : ∀ x ∈ X, a*x ∈ Y
  act : ∀ x : X, (high ((numericallyZero τ Y X).mkQ ⟨_,map x x.property⟩)).val =
    ω * (low ((numericallyZero τ X Y).mkQ x)).val
  equal : finrank K (span K (X : Set V)) = finrank K (span K (Y : Set V))
  top : ∀ x ∈ span K (X : Set V), Nonempty (Cyclic.Bundle V D r a x)

namespace Reduction

variable {A C : Submodule ℚ R} {ω : R} {D r : ℕ} (H : Reduction τ A C ω D r)

omit [FiniteDimensional K V] in
theorem power (hr : 0 < r) : SpanPower K H.X H.Y H.a := by
  refine ⟨H.map, ?_, H.equal⟩
  intro x hx hz
  obtain ⟨B⟩ := H.top x hx
  exact Cyclic.top_chern B hr hz

theorem finite_low (H : Reduction τ A C ω D r) : FiniteDimensional ℚ A := by
  let : FiniteDimensional ℚ (Numerical τ H.X H.Y) :=
    finite_numerical _ _ _ H.tests H.linear
  exact Module.Finite.of_surjective H.low.toLinearMap H.low.surjective

theorem numerical_dimensions (H : Reduction τ A C ω D r) : finrank ℚ A = finrank ℚ C := by
  let : FiniteDimensional ℚ (Numerical τ H.X H.Y) :=
    finite_numerical _ _ _ H.tests H.linear
  let : FiniteDimensional ℚ (Numerical τ H.Y H.X) :=
    finite_numerical _ _ _ (H.tests.flip _ _ _) H.linear
  exact H.low.finrank_eq.symm.trans ((numerical_finrank_eq _ _ _ H.tests).trans H.high.finrank_eq)

include H in
theorem injective (hr : 0 < r) : ∀ a ∈ A, ω*a = 0 → a = 0 := by
  intro a ha he
  obtain ⟨q,hq⟩ := H.low.surjective ⟨a,ha⟩
  obtain ⟨x,rfl⟩ := (numericallyZero τ H.X H.Y).mkQ_surjective q
  have act := H.act x
  rw [hq] at act
  have hz : (⟨_,H.map x x.property⟩ : H.Y) ∈ numericallyZero τ H.Y H.X := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply H.high.injective
    rw [map_zero]
    exact Subtype.ext (act.trans he)
  have hlo : (numericallyZero τ H.X H.Y).mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((H.power hr).reflect H.linear x hz)
  rw [hlo, map_zero] at hq
  exact congrArg Subtype.val hq.symm

include H in
theorem surjective (hr : 0 < r) : ∀ b ∈ C, ∃ a ∈ A, ω*a = b := by
  let : FiniteDimensional ℚ A := H.finite_low
  let : FiniteDimensional ℚ (Numerical τ H.Y H.X) :=
    finite_numerical _ _ _ (H.tests.flip _ _ _) H.linear
  let : FiniteDimensional ℚ C := Module.Finite.of_surjective H.high.toLinearMap H.high.surjective
  have hm (a : A) : ω * a.val ∈ C := by
    obtain ⟨q,hq⟩ := H.low.surjective a
    obtain ⟨x,rfl⟩ := (numericallyZero τ H.X H.Y).mkQ_surjective q
    have he := H.act x
    rw [hq] at he
    rw [← he]
    exact Subtype.property _
  let f : A →ₗ[ℚ] C :=
    ((LinearMap.mul ℚ R ω).comp A.subtype).codRestrict C hm
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (H.injective hr x x.property (congrArg Subtype.val hx))
  intro b hb
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    H.numerical_dimensions).mp hi ⟨b,hb⟩
  exact ⟨a, a.property, congrArg Subtype.val ha⟩

end Reduction

theorem Slice.positive_of_reductions (d : Slice tr L Ω)
    (Θ : R) (i s p : ℕ) (hp : 0 < p) (hs : 0 < s)
    (cur : Reduction τ d.A d.C Ω (2*i+s) s)
    (prev : Reduction τ d.Z d.D (L^2*Ω) (2*i+s) (s+2))
    (covers : ∀ x : d.primitive, ∀ q : ℕ, 0 < q → Nat.Coprime p q →
      ∃ B : Bundle tr L Ω Θ x.val (q:ℚ)⁻¹ s, B.MiddleSign i) :
    Positive (M := d.primitive) (d.form i) := by
  let : FiniteDimensional ℚ d.A := cur.finite_low
  exact d.positive Θ i s p hp (cur.injective hs) (prev.surjective (by omega)) covers

/-- In codimension zero the preceding complementary target vanishes. -/
theorem Slice.positive_zero (d : Slice tr L Ω)
    (Θ : R) (s p : ℕ) (hp : 0 < p) (hs : 0 < s) (hD : d.D = ⊥)
    (cur : Reduction τ d.A d.C Ω s s)
    (covers : ∀ x : d.primitive, ∀ q : ℕ, 0 < q → Nat.Coprime p q →
      ∃ B : Bundle tr L Ω Θ x.val (q:ℚ)⁻¹ s, B.MiddleSign 0) :
    Positive (M := d.primitive) (d.form 0) := by
  let : FiniteDimensional ℚ d.A := cur.finite_low
  have he : d.Previous := by
    intro w hw
    rw [hD, Submodule.mem_bot] at hw
    exact ⟨0,d.Z.zero_mem,(mul_zero _).trans hw.symm⟩
  exact d.positive Θ 0 s p hp (cur.injective hs) he covers

end Nilsson.Hodge.Mixed

#print axioms Nilsson.Hodge.Mixed.Reduction.injective
#print axioms Nilsson.Hodge.Mixed.Reduction.surjective
#print axioms Nilsson.Hodge.Mixed.Slice.positive_of_reductions

#print axioms Nilsson.Hodge.Mixed.Slice.positive_zero
