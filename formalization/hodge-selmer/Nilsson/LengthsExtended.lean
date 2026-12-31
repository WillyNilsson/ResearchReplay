module

public import Nilsson.LengthsFinal

/-!
Adding c unpaired final vectors to any ordered plan.
With c ≤ 1 perfectness of the finite quotient recovers all targets.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Selmer Symplectic
open scoped Classical
attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a

variable {I : Type} [LinearOrder I] [Fintype I] {q : ℕ} (P : Plan I q) (c : ℕ)

abbrev Extended (I : Type) (c : ℕ) := I ⊕ₗ Fin c

def depth (i : Extended I c) := Sum.elim P.d (fun _ => q) (ofLex i)

def partner (i : Extended I c) : Extended I c :=
  toLex (Sum.map P.mate id (ofLex i))

def strict (k i : Extended I c) : ℕ :=
  if k = partner P c i then 2^(depth P c i) else 0

def extended_pattern {M : Extended I c → Extended I c → ℕ}
    (h : ∀ i k, k < i → M k i ≡ strict P c k i [MOD 2^q]) :
    TailPattern M q where
  d := depth P c
  bound := by
    intro x
    obtain ⟨i|i,rfl⟩ := toLex.surjective x
    · exact (P.bound i).le
    exact le_rfl
  sorted := by
    intro x y
    obtain ⟨i|i,rfl⟩ := toLex.surjective x <;>
      obtain ⟨j|j,rfl⟩ := toLex.surjective y
    · exact fun h => P.sorted (Sum.Lex.inl_le_inl_iff.mp h)
    · exact fun _ => (P.bound i).le
    · exact fun h => False.elim ((Sum.Lex.inl_lt_inr _ _).not_ge h)
    exact fun _ => le_rfl
  mate := partner P c
  swap := by
    intro x
    obtain ⟨i|i,rfl⟩ := toLex.surjective x
    · exact congrArg (fun y => toLex (Sum.inl y : I ⊕ Fin c)) (P.swap i)
    rfl
  distinct := by
    intro x
    obtain ⟨i|i,rfl⟩ := toLex.surjective x
    · exact fun _ he => P.distinct i (Sum.inl.inj (toLex.injective he))
    exact fun he => False.elim ((lt_irrefl q) he)
  same := by
    intro x
    obtain ⟨i|i,rfl⟩ := toLex.surjective x
    · exact P.same i
    rfl
  upper := fun i k hki => (h i k hki).of_dvd (pow_dvd_pow _ (min_le_left _ _))

theorem final_count : mult (depth P c) q = c := by
  let f : Fin c → {i // depth P c i = q} := fun a => ⟨toLex (.inr a),rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ he => Sum.inr.inj (toLex.injective (congrArg Subtype.val he))
    rintro ⟨x,hx⟩
    obtain ⟨i|i,rfl⟩ := toLex.surjective x
    · exact False.elim ((P.bound i).ne hx)
    exact ⟨i,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin _)

def remaining_target : Remaining (depth P c) q ≃+ P.Target × P.Target :=
  let Z := fun i : {i // depth P c i ≠ q} => ZMod (2^(depth P c i.val+1))
  let f : I → {i // depth P c i ≠ q} := fun i => ⟨toLex (.inl i),(P.bound i).ne⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ he => Sum.inl.inj (toLex.injective (congrArg Subtype.val he))
    rintro ⟨x,hx⟩
    obtain ⟨i|i,rfl⟩ := toLex.surjective x
    · exact ⟨i,rfl⟩
    exact False.elim (hx rfl)
  let e := Equiv.ofBijective f hf
  let g : Remaining (depth P c) q ≃+ Product (fun i => P.d i+1) :=
    { toEquiv := (Equiv.piCongrLeft Z e).symm
      map_add' := fun _ _ => rfl }
  let p : Pattern P.entry q :=
    ⟨P.d,P.bound,P.sorted,P.mate,P.swap,P.distinct,P.same,fun _ _ _ => Nat.ModEq.refl _⟩
  g.trans p.split

def family (Y : Fiber I q) : Family Y.G Y.H where
  π := Y.π
  onto := Y.onto
  half := by
    intro x
    obtain ⟨z,hz,h⟩ := Y.half x x.property
    exact ⟨⟨z,hz⟩,Subtype.ext h⟩

def Outcome (G : Type) [AddCommGroup G] (c : ℕ) (Y : Fiber I q) : Prop :=
  Nat.card (Tor Y.π.ker 1) = 2^c ∧ Nonempty (Y.H ≃+ G × G)

theorem final_target (hc : c ≤ 1) (Y : Fiber (Extended I c) q)
    [Finite Y.H] (hQ : Perfect Y.H QZ)
    (h : ∀ i k, k < i → Y.S.M k i ≡ strict P c k i [MOD 2^q]) :
    Outcome P.Target c Y := by
  let A := extended_pattern P c h
  have he : mult A.d q = c := final_count P c
  obtain ⟨hr,_,⟨g⟩⟩ := prescribed Y.S A (family Y) Y.primary hQ (he.trans_le hc)
  exact ⟨hr.trans (by rw [he]),⟨g.trans (remaining_target P c)⟩⟩

end Nilsson.Lengths
