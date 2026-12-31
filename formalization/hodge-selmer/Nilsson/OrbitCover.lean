module

public import Nilsson.ShortProduct
public import Nilsson.ShaBaseTransfer

/-! Relating a failed separation to an orbit. We require an orbit
representative for every independent pair. Distinct representatives
are free to recover the same curve. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Matrix Module
open scoped Classical

variable {P X Y J : Type*} [Fintype P]
  {k ι : P → Type*} [∀ p, Field (k p)] [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
  {O : J → Type*}
  (A : ∀ _j : J, ∀ p : P, Matrix (ι p) (ι p) (k p))
  (D : ∀ j, O j → ∀ p : P, Matrix (ι p) (ι p) (k p))
  (source : ∀ j, O j → X) (bit : ∀ x, P → V x → V x → F)

def Covers := ∀ (x : X) (v w : V x), LinearIndependent F ![v,w] →
  ∃ (j : J) (o : O j), source j o = x ∧
    ∀ p : P, bit x p v w = 0 → Bit.matrixTest (A j p) (D j o p)

def Passes (j : J) (o : O j) := ∀ p : P, Bit.matrixTest (A j p) (D j o p)

variable [Fintype J] [∀ j, Finite (O j)] [Finite X] [∀ x, Finite (V x)]
    (cover : Covers A D source bit)
include cover

omit [Fintype P] [∀ x, Finite (V x)] in
theorem orbit_coverage :
    Nat.card X ≤ Nat.card {x // Separates (bit x)} +
      ∑ j : J, Nat.card {o // Passes A D j o} := by
  let f : ({x // Separates (bit x)} ⊕ Σ j, {o // Passes A D j o}) → X :=
    Sum.elim Subtype.val fun u => source u.1 u.2.val
  have hs : Function.Surjective f := by
    intro x
    by_cases h : Separates (bit x)
    · exact ⟨Sum.inl ⟨x,h⟩,rfl⟩
    unfold Separates at h
    push Not at h
    obtain ⟨v,w,hi,hb⟩ := h
    obtain ⟨j,o,ho,H⟩ := cover x v w hi
    exact ⟨Sum.inr ⟨j,o,fun p => H p (hb p)⟩,ho⟩
  have h := Nat.card_le_card_of_surjective f hs
  rw [Nat.card_sum,Nat.card_sigma] at h
  exact h

variable [Finite Y]
  (B : ∀ x, (P → F) → Pairing (V x))
  (law : ∀ x, BitLaw (B x) (bit x)) (alt : ∀ x u, Alt (B x u))
  (data : ∀ x u, Minimal (B x u) → Data (B x u))
  (f : X → (P → F) → Y) (inj : ∀ u, Function.Injective fun x => f x u)
  (Q : Y → Prop) (transfer : ∀ x u h, (data x u h).Outcome → Q (f x u))

include law alt inj transfer

theorem orbit_twists :
    Nat.card X ≤ 3 * Nat.card {y // Q y} +
      ∑ j : J, Nat.card {o // Passes A D j o} := by
  refine (orbit_coverage A D source bit cover).trans (Nat.add_le_add_right ?_ _)
  let S := {x // Separates (bit x)}
  exact twist_count (V := fun x : S => V x.val) (fun x => B x.val) (fun x => bit x.val)
    (fun x => law x.val) (fun x => x.property) (fun x => alt x.val)
    (fun x => data x.val) (fun x => f x.val) (fun u x y h => Subtype.ext (inj u h))
    Q (fun x => transfer x.val)

end Nilsson.ShaBase
end
