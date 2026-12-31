module

public import Nilsson.ShaBaseMinimal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith

/-! The bit law eq:ctbits implies exactly the balance used in the mean.
No independence between the responses of different pairs is needed. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {V P : Type*} [AddCommGroup V] [Module F V] [Finite V] [Fintype P]
  (B : (P → F) → Pairing V) (bit : P → V → V → F)

def BitLaw := ∀ u x y, LinearIndependent F ![x,y] → B u x y = B 0 x y + ∑ p, u p * bit p x y

def Separates := ∀ x y, LinearIndependent F ![x,y] → ∃ p, bit p x y ≠ 0

omit [Finite V] in
theorem flip_bit (law : BitLaw B bit) (x y : V) (hxy : LinearIndependent F ![x,y]) (p : P) (u : P → F) :
    B (u + Pi.single p 1) x y = B u x y + bit p x y := by
  rw [law _ _ _ hxy,law u _ _ hxy]
  simp [Pi.add_apply,add_mul,sum_add_distrib,Pi.single_apply,ite_mul,add_assoc]

omit [Finite V] in
theorem balanced_iff (law : BitLaw B bit) : Balanced B ↔ Separates bit := by
  constructor
  · intro hb x y hxy
    by_contra! h
    have hc (u : P → F) : B u x y = B 0 x y := by rw [law u _ _ hxy]; simp [h]
    have he := hb x y hxy
    simp_rw [hc] at he
    rw [sum_const,card_univ,nsmul_eq_mul] at he
    have hp : (Fintype.card (P → F) : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    exact (mul_ne_zero hp (show sign (B 0 x y) ≠ 0 by unfold sign; split <;> norm_num)) he
  intro hs x y hxy
  obtain ⟨p,hp⟩ := hs x y hxy
  have he := Equiv.sum_comp (Equiv.addRight (Pi.single p (1:F))) (fun u => sign (B u x y))
  have hone : bit p x y = 1 := (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ hp
  have hn : ∀ a : F, sign (a+1) = -sign a := by
    intro a
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) a with rfl|rfl <;>
      simp [sign,show (1:F)+1 = 0 by decide]
  simp only [Equiv.coe_addRight,flip_bit B bit law x y hxy,hone,hn,sum_neg_distrib] at he
  omega

theorem bit_minimal (law : BitLaw B bit) (sep : Separates bit) (alt : ∀ u, Alt (B u)) :
    ∃ u, finrank F (ker (B u)) = finrank F V % 2 :=
  exists_minimal B alt ((balanced_iff B bit law).mpr sep)

end Nilsson.ShaBase
end
