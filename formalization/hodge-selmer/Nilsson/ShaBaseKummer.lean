module

public import Nilsson.ShaBaseGroup
import Mathlib.Tactic.Linarith

/-! Passage from the finite quotient back to the entire two-primary
group and the numerical Kummer input. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {V G C H : Type*} [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup G] [AddCommGroup C] [AddCommGroup H] {B : Pairing V}

abbrev Two (G : Type*) [AddCommGroup G] := {g : G // (2:ℕ) • g = 0}

namespace Realization
variable (R : Realization B G C)

include R in
theorem corank (h : Minimal B) (c : ℕ)
    (kummer : Nat.card V = 2^c * Nat.card (Two G)) : c = finrank F V % 2 := by
  obtain ⟨e⟩ := R.identify h
  have he : Nat.card (Two G) = Nat.card G :=
    Nat.card_congr { toFun := Subtype.val,
                      invFun := fun g => ⟨g,R.elementary h g⟩,
                      left_inv := fun _ => rfl,
                      right_inv := fun _ => rfl }
  rw [he,Nat.card_congr e.toEquiv,Module.natCard_eq_pow_finrank (K := F) (V := V),
    Module.natCard_eq_pow_finrank (K := F) (V := Fin (finrank F V - finrank F V % 2) → F),
    finrank_pi,Fintype.card_fin,show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card],
    ← pow_add] at kummer
  have hh := Nat.pow_right_injective (by decide : 1 < 2) kummer
  have hle := Nat.mod_le (finrank F V) 2
  omega

end Realization

structure Lift (R : Realization B G C) (H : Type*) [AddCommGroup H] where
  primary : Primary H
  quotient : H →+ G
  fromBase : V →+ H
  spans : ∀ h, (2:ℕ) • h = 0 → ∃ x, fromBase x = h
  commutes : ∀ x, quotient (fromBase x) = R.proj x

namespace Lift
variable {R : Realization B G C} (L : Lift R H)

theorem onto (h : Minimal B) : Function.Surjective L.quotient := by
  intro g
  obtain ⟨x,hx⟩ := R.spans g (R.elementary h g)
  exact ⟨L.fromBase x,(L.commutes x).trans hx⟩

theorem injective_even (h : Minimal B) (even : finrank F V % 2 = 0) : Function.Injective L.quotient := by
  apply injective_of_two L.primary
  intro y hy he
  obtain ⟨x,rfl⟩ := L.spans y hy
  rw [L.commutes,← R.radical_iff h] at he
  have hz : ker B = ⊥ := Submodule.finrank_eq_zero.mp
    ((show finrank F (ker B) = _ from h).trans even)
  rw [hz,Submodule.mem_bot] at he
  rw [he,map_zero]

omit [Finite V] in
theorem injective_finite [Finite H]
    (divisible : ∀ h, L.quotient h = 0 → ∃ t, L.quotient t = 0 ∧ (2:ℕ) • t = h) :
    Function.Injective L.quotient := by
  have hu (n : ℕ) (h : H) (hh : L.quotient h = 0) : ∃ t, (2^n : ℕ) • t = h := by
    induction n generalizing h with
    | zero => exact ⟨h,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,hg'⟩ := divisible h hh
      obtain ⟨y,hy⟩ := ih g hg
      exact ⟨y,by rw [pow_succ',mul_smul,hy,hg']⟩
  obtain ⟨n,hn⟩ := finite_exponent L.primary
  intro x y he
  obtain ⟨t,ht⟩ := hu n (x-y) (by rw [map_sub,he,sub_self])
  exact sub_eq_zero.mp (ht.symm.trans (hn t))

include L in
theorem entire (h : Minimal B) (even : finrank F V % 2 = 0) :
    Nonempty (H ≃+ (Fin (finrank F V) → F)) := by
  have hh := R.identify h
  rw [even,Nat.sub_zero] at hh
  exact ⟨(AddEquiv.ofBijective L.quotient ⟨L.injective_even h even,L.onto h⟩).trans hh.some⟩

end Lift
end Nilsson.ShaBase
end
