module

public import Nilsson.LengthsDoubling

/-!
Quadratic base change after the restriction and norm maps are given.
Finiteness precedes the use of pairing perfection on the upper group.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

variable {A : Type} [AddCommGroup A]

@[instance_reducible] def rationalDiv : DivisibleBy QZ ℤ := by
  apply divisibleByOfSMulRightSurj
  intro n hn x
  let p := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℚ))
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℚ)) x
  refine ⟨p (r/n),?_⟩
  have he : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  change n • p (r/n) = p r
  rw [← map_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ he]

theorem adjoint_onto (r : A →+ H) (c : H →+ A) (inj : Function.Injective r)
    (Q : Perfect A QZ) (P : Perfect H QZ)
    (adj : ∀ x y, Q.B (c x) y = P.B x (r y)) : Function.Surjective c := by
  let _ := rationalDiv
  let _ : Module.Injective ℤ QZ := (Module.Baer.of_divisible QZ).injective
  intro a
  obtain ⟨g,hg⟩ := Module.Injective.out r.toIntLinearMap inj (Q.B a).toIntLinearMap
  obtain ⟨x,hx⟩ := P.iso.2 g.toAddMonoidHom
  refine ⟨x,Q.iso.1 (AddMonoidHom.ext fun y => ?_)⟩
  rw [adj,hx]
  exact hg y

theorem finite_from_norm [Finite A] [Finite (Tor H 1)]
    (r : A →+ H) (c : H →+ A) (norm : ∀ x, r (c x) = (2 : ℕ) • x) : Finite H := by
  have _ : Finite r.range := Finite.of_surjective _ r.rangeRestrict_surjective
  have h : Doubles H ≤ r.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨c x,norm x⟩
  have _ : Finite (Doubles H) := Finite.of_injective
    (fun x : Doubles H => (⟨x.val,h x.property⟩ : r.range))
    (fun _ _ he => by have hu := congrArg Subtype.val he; exact Subtype.ext hu)
  exact (doubleQuotient H).finite

theorem tower [Finite G] [Finite (Tor H 1)] (gp : Primary G)
    (base : A ≃+ Doubles G × Doubles G)
    (r : A →+ H) (c : H →+ A) (norm : ∀ x, r (c x) = (2 : ℕ) • x)
    (inj : Finite H → Function.Injective r)
    (duality : Finite H → ∃ (Q : Perfect A QZ) (P : Perfect H QZ),
      ∀ x y, Q.B (c x) y = P.B x (r y))
    (delta : Nat.card (Tor H 1) = Nat.card (Tor G 1) ^ 2) :
    Finite H ∧ Function.Surjective c ∧ Nonempty (H ≃+ G × G) := by
  have _ : Finite A := Finite.of_equiv _ base.symm.toEquiv
  have hf := finite_from_norm r c norm
  obtain ⟨Q,P,hp⟩ := duality hf
  have hi := inj hf
  have onto := adjoint_onto r c hi Q P hp
  let D : Descend H A :=
    ⟨c,onto,fun x => by rw [← norm,← map_zero r,hi.eq_iff]⟩
  have hd : Primary (Doubles G) := by
    intro x
    obtain ⟨d,h⟩ := gp x.val
    exact ⟨d,Subtype.ext h⟩
  have hH : Primary H := by
    intro x
    obtain ⟨j,h⟩ := hd.square (base (c x))
    refine ⟨j+1,(D.tor_iff j x).mpr ?_⟩
    apply base.injective
    rw [map_nsmul,map_zero]
    exact h
  refine ⟨hf,onto,compare hH gp.square D (doubleQuotient G).square base ?_⟩
  rw [tor_prod,delta,pow_two]

end Nilsson.Lengths
