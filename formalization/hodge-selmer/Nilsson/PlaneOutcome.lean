module

public import Nilsson.PlaneRational
public import Nilsson.TargetOutcome

/-!
The conditional height implication with the desired primary group
itself supplied by the user, assuming existence of a perfect
alternating pairing. No factorization or cyclic list is required.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Symplectic

open Selmer Hessian Filter Digits Weighted Obstruction
open scoped Classical

section Width

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def twoWidth (H : Type) [AddCommGroup H] := Nat.log 2 (Nat.card (Killed H))

theorem exact_width [Finite G] (e : H ≃+ G × G) {q : ℕ}
    (killed : ∀ v : H, (2^q : ℕ) • v = 0) : width G = twoWidth H := by
  let f : Killed H ≃ Killed (G × G) :=
    Equiv.subtypeEquiv e.toEquiv fun x => by
      change (2 : ℕ) • x = 0 ↔ (2 : ℕ) • e x = 0
      rw [← map_nsmul,← map_zero e,e.injective.eq_iff]
  let g : Killed (G × G) ≃ Killed G × Killed G :=
    { toFun := fun x => (⟨x.val.1,congrArg Prod.fst x.property⟩,
        ⟨x.val.2,congrArg Prod.snd x.property⟩)
      invFun := fun x => ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨ι,fi,d,_,⟨u⟩⟩ := cyclic_powers G q (IsDouble.killed e killed)
  let v : Killed (∀ i, ZMod (2^(d i+1))) ≃ Killed G :=
    Equiv.subtypeEquiv u.toEquiv fun x => by
      change (2 : ℕ) • x = 0 ↔ (2 : ℕ) • u x = 0
      rw [← map_nsmul,← map_zero u,u.injective.eq_iff]
  rw [twoWidth,width,Nat.card_congr (f.trans g),Nat.card_prod,
    ← Nat.card_congr v,killed_product,← pow_add,Nat.log_pow (by decide : 1 < 2),
    Nat.log_pow (by decide : 1 < 2),Nat.two_mul]

attribute [local instance] Observation.point Observation.fg Observation.sha

def attained (A : Observation) (H : Type) [AddCommGroup H] : Prop :=
  Finite A.Points ∧ Module.finrank ℤ A.Points = 0 ∧
  (∀ x : A.Points, (2 : ℕ) • x = 0 → x = 0) ∧ Nonempty (A.Sha ≃+ H)

theorem goal_eq (A : Observation) (e : H ≃+ G × G) :
    A.goal G = attained A H := by
  apply propext
  constructor
  · rintro ⟨hf,hr,ht,⟨u⟩⟩
    exact ⟨hf,hr,ht,⟨u.trans e.symm⟩⟩
  rintro ⟨hf,hr,ht,⟨u⟩⟩
  exact ⟨hf,hr,ht,⟨u.trans e⟩⟩

end Width

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {L : ℕ}
def ExactTransfer (G : J → Type) [∀ t, AddCommGroup (G t)] (L : ℕ) :=
  ∃ n : ℕ, ∀ h ≥ n, ∀ (X Y : ℝ → Type) [∀ x, Finite (X x)] [∀ x, Finite (Y x)]
    (B M : Type) [Fintype B] [DecidableEq B] [Fintype M] [Nonempty M]
    (total : ℝ → ℕ) (K D : ℝ), 0 < K → 0 < D →
    (∀ᶠ x in atTop, 0 < total x) →
    (∀ᶠ x in atTop, Nat.card (Y x) ≤ total x) →
    (∀ᶠ x in atTop, (total (x*K) : ℝ) ≤ D * total x) →
    0 < proportion (fun x => Nat.card (X x)) total →
    ∀ A : ∀ x, Y x → J → Observation,
    (∀ᶠ x in atTop, ∃ tw : X x → M → Bits B → Y (x*K),
      (∀ m c, Function.Injective fun a => tw a m c) ∧
      (∀ a, Nonempty (ObservedPool (fun t => Fin (twoWidth (G t))) L h B M
        (fun m c => A (x*K) (tw a m c))))) →
    0 < proportion (fun x => Nat.card {y // ∀ t, attained (A x y t) (G t)}) total


variable (H : J → Type) [∀ t, AddCommGroup (H t)] [∀ t, Finite (H t)]

theorem exact_transfer (inverse : 0 < L → TensorInverse)
    (killed : ∀ t, ∀ v : H t, (2^(L+2) : ℕ) • v = 0)
    (perfect : ∀ t, Nonempty (Perfect (H t) QZ)) : ExactTransfer H L := by
  choose G ga fg hs using fun t =>
    (perfect t).some.isDouble (fun v => ⟨L+2,killed t v⟩)
  let e (t : J) := (hs t).some
  have he : (fun t => twoWidth (H t)) = (fun t => width (G t)) :=
    funext fun t => (exact_width (e t) (killed t)).symm
  obtain ⟨n,hn⟩ := group_transfer G inverse (fun t => IsDouble.killed (e t) (killed t))
  refine ⟨n,?_⟩
  intro h hh X Y _ _ B M _ _ _ _ total K D hk hd pos ub growth pa A realize
  let good (d : J → ℕ) := ∀ᶠ x in atTop, ∃ tw : X x → M → Bits B → Y (x*K),
      (∀ m c, Function.Injective fun a => tw a m c) ∧
      (∀ a, Nonempty (ObservedPool (fun t => Fin (d t)) L h B M
        (fun m c => A (x*K) (tw a m c))))
  change good (fun t => twoWidth (H t)) at realize
  rw [he] at realize
  have hu := hn h hh X Y B M total K D hk hd pos ub growth pa A realize
  have goal (x : ℝ) (y : Y x) : (∀ t, (A x y t).goal (G t)) =
      (∀ t, attained (A x y t) (H t)) :=
    congrArg (fun p : J → Prop => ∀ t, p t) (funext fun t => goal_eq (A x y t) (e t))
  simp_rw [goal] at hu
  exact hu

theorem exact_four (killed : ∀ t, ∀ v : H t, (4 : ℕ) • v = 0)
    (perfect : ∀ t, Nonempty (Perfect (H t) QZ)) : ExactTransfer H 0 :=
  exact_transfer H (fun h => False.elim ((lt_irrefl 0) h)) killed perfect

theorem exact_all (inverse : TensorInverse)
    (primary : ∀ t, ∀ v : H t, ∃ d : ℕ, (2^d : ℕ) • v = 0)
    (perfect : ∀ t, Nonempty (Perfect (H t) QZ)) : ∃ L, ExactTransfer H L := by
  obtain ⟨L,hL⟩ := common_power H primary
  exact ⟨L,exact_transfer H (fun _ => inverse) hL perfect⟩
end Nilsson.Symplectic
