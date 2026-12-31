module

public import Nilsson.ShortForms
public import Nilsson.ShortLabels
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Equidistribution of the quadratic coefficient by translation.
The depressed slice is the two-division cubic of a short model. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Polynomial
open scoped Classical

variable {k : Type*} [Field k]

def short (u : k × k) : k[X] := X^3 + C u.1*X + C u.2

abbrev GoodShort (k : Type*) [Field k] := {u : k × k // Irreducible (short u)}

theorem short_eq (a b : k) : short (a,b) = named 0 a b := by simp [short,named]

theorem translate_iff (t a b : k) :
    Irreducible (short (a,b)) ↔
      Irreducible (named (3*t) (3*t^2+a) (t^3+a*t+b)) := by
  rw [short_eq,named_irr,named_irr]
  constructor
  · intro h x
    convert h (x+t) using 1
    ring
  intro h x
  convert h (x-t) using 1
  ring

def translate (s : k × GoodShort k) : Cubics k :=
  let t := s.1
  let a := s.2.val.1
  let b := s.2.val.2
  let m := named_degree (3*t) (3*t^2+a) (t^3+a*t+b)
  ⟨_,m.monic,(translate_iff t a b).mp s.2.property,m.natDegree_eq⟩

theorem translate_injective (h : (3 : k) ≠ 0) : Function.Injective (translate (k := k)) := by
  rintro ⟨t,⟨⟨a,b⟩,_⟩⟩ ⟨u,⟨⟨c,d⟩,_⟩⟩ he
  obtain ⟨ht,ha,hb⟩ := named_inj (congrArg Subtype.val he)
  change 3*t = 3*u at ht
  change 3*t^2+a = 3*u^2+c at ha
  change t^3+a*t+b = u^3+c*u+d at hb
  obtain rfl := mul_left_cancel₀ h ht
  obtain rfl := add_left_cancel ha
  obtain rfl := add_left_cancel hb
  rfl

theorem translate_surjective (h : (3 : k) ≠ 0) : Function.Surjective (translate (k := k)) := by
  rintro ⟨p,hp,hi,hd⟩
  let t := p.coeff 2 / 3
  let a := p.coeff 1 - 3*t^2
  let b := p.coeff 0 - (t^3+a*t)
  have he : named (3*t) (3*t^2+a) (t^3+a*t+b) = p := by
    have ht : 3*t = p.coeff 2 := mul_div_cancel₀ _ h
    rw [ht,show 3*t^2+a = p.coeff 1 from add_sub_cancel ..,
      show t^3+a*t+b = p.coeff 0 from add_sub_cancel ..]
    exact (named_exists p hp hd).symm
  have hn := (translate_iff t a b).mpr (he.symm ▸ hi)
  exact ⟨⟨t,⟨(a,b),hn⟩⟩,Subtype.ext he⟩

theorem short_count [Finite k] (h : (3 : k) ≠ 0) :
    3 * Nat.card (GoodShort k) = Nat.card k ^ 2 - 1 := by
  let e := Equiv.ofBijective translate ⟨translate_injective h,translate_surjective h⟩
  have hc := cubic_count k
  rw [← Nat.card_congr e,Nat.card_prod] at hc
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := k))
  rw [mul_left_comm,hc,Nat.mul_sub,mul_one,pow_succ' (Nat.card k) 2]

end Nilsson.Bit
end
