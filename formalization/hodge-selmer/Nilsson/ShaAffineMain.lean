module

public import Nilsson.ShaAffineSites
public import Nilsson.ShaBaseTransfer

/-! Local invariant inputs yield the change of pairing on independent
pairs, and hence the downstream two-primary conclusion. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Finset
open scoped Classical

variable {P C V : Type*} [Fintype P] [AddCommGroup C]
    [AddCommGroup V] [Module F V] [Finite V]

/-- A finite collection of local charts for one independent pair.
Extra places may depend on the pair. The two pairing formulas use
the same initial cochains. -/
structure Charts (ι : F →+ C) (values : (P → F) → F) (bit : P → F) where
  T : Type
  [ft : Fintype T]
  selected : P → Local P ι
  extra : T → Local P ι
  at_selected : ∀ p, (selected p).Selected p (bit p)
  at_extra : ∀ t, (extra t).Silent ∨ (extra t).Unramified
  original : ι (values 0) = (∑ p, (selected p).inv (selected p).original) +
    ∑ t, (extra t).inv (extra t).original
  twisted : ∀ u, ι (values u) = (∑ p, (selected p).inv ((selected p).twisted u)) +
    ∑ t, (extra t).inv ((extra t).twisted u)

attribute [local instance] Charts.ft

namespace Charts
variable {ι : F →+ C} {values : (P → F) → F} {bit : P → F}
    (A : Charts ι values bit)

include A in
theorem change (faithful : Function.Injective ι) (u : P → F) :
    values u = values 0 + ∑ p, u p * bit p := by
  apply faithful
  rw [map_add,← sub_eq_iff_eq_add',A.twisted,A.original,add_sub_add_comm,
    ← sum_sub_distrib,← sum_sub_distrib,map_sum]
  have hs (p : P) := (A.selected p).selected_bit p (bit p) (A.at_selected p) u
  have he (t : A.T) : (A.extra t).difference u = 0 := by
    rcases A.at_extra t with h|h
    · exact (A.extra t).silent_zero h u
    exact (A.extra t).unramified_zero h u
  unfold Local.difference at hs he
  simp_rw [hs,he,sum_const_zero,add_zero]

end Charts

section Main
variable (ι : F →+ C) (faithful : Function.Injective ι)
  (B : (P → F) → Pairing V) (bit : P → V → V → F)
  (localData : ∀ x y, LinearIndependent F ![x,y] →
    Nonempty (Charts ι (fun u => B u x y) (fun p => bit p x y)))

include faithful localData

omit [Finite V] in
theorem ctbits : BitLaw B bit := fun u x y h => (localData x y h).some.change faithful u

theorem from_local_charts (sep : Separates bit) (D : ∀ u, Data (B u)) :
    ∃ u, (D u).Outcome := shabase B bit (ctbits ι faithful B bit localData) sep D

theorem from_local_many (sep : Separates bit) (D : ∀ u, Data (B u)) :
    let q := 2^(Module.finrank F V % 2)
    4*q*Fintype.card (P → F) < 3 * Fintype.card (P → F) +
      3*q*Nat.card {u // (D u).Outcome} :=
  shabase_many B bit (ctbits ι faithful B bit localData) sep D

end Main
end Nilsson.ShaBase
end
