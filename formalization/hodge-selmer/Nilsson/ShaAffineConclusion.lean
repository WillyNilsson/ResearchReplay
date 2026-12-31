module

public import Nilsson.ShaAffineInertia

/-! The local cochain construction reaches the elementary-quotient
selection criterion with explicit hypotheses on the places. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Finset
open scoped Classical

variable {P C V : Type*} [Fintype P] [AddCommGroup C]
    [AddCommGroup V] [Module F V] [Finite V]

structure Places (ι : F →+ C) (values : (P → F) → F) (bit : P → F) where
  T : Type
  [ft : Fintype T]
  selected : P → Local P ι
  extra : T → Local P ι
  at_selected : ∀ p, (selected p).Tested p (bit p)
  at_extra : ∀ t, (extra t).Ordinary
  original : ι (values 0) = (∑ p, (selected p).inv (selected p).original) +
    ∑ t, (extra t).inv (extra t).original
  twisted : ∀ u, ι (values u) = (∑ p, (selected p).inv ((selected p).twisted u)) +
    ∑ t, (extra t).inv ((extra t).twisted u)

attribute [local instance] Places.ft

namespace Places
variable {ι : F →+ C} {values : (P → F) → F} {bit : P → F}
    (A : Places ι values bit)

include A in
theorem change (faithful : Function.Injective ι) (u : P → F) :
    values u = values 0 + ∑ p, u p * bit p := by
  apply faithful
  rw [map_add,← sub_eq_iff_eq_add',A.twisted,A.original,add_sub_add_comm,
    ← sum_sub_distrib,← sum_sub_distrib,map_sum]
  have hs (p : P) := (A.selected p).selected_bit p (bit p)
    ((A.selected p).tested_selected p (bit p) (A.at_selected p)) u
  have he (t : A.T) := (A.extra t).ordinary_zero (A.at_extra t) u
  unfold Local.difference at hs he
  simp_rw [hs,he,sum_const_zero,add_zero]

end Places

section Main
variable (ι : F →+ C) (faithful : Function.Injective ι)
  (B : (P → F) → Pairing V) (bit : P → V → V → F)
  (localData : ∀ x y, LinearIndependent F ![x,y] →
    Nonempty (Places ι (fun u => B u x y) (fun p => bit p x y)))

include faithful localData

omit [Finite V] in
theorem ctbits_of_places : BitLaw B bit := fun u x y h => (localData x y h).some.change faithful u

theorem shabase_of_places (sep : Separates bit) (D : ∀ u, Data (B u)) :
    ∃ u, (D u).Outcome := shabase B bit (ctbits_of_places ι faithful B bit localData) sep D

theorem many_of_places (sep : Separates bit) (D : ∀ u, Data (B u)) :
    let q := 2^(Module.finrank F V % 2)
    4*q*Fintype.card (P → F) < 3 * Fintype.card (P → F) +
      3*q*Nat.card {u // (D u).Outcome} :=
  shabase_many B bit (ctbits_of_places ι faithful B bit localData) sep D

end Main
end Nilsson.ShaBase
end
