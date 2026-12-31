module

public import Nilsson.LengthsExtended
public import Nilsson.TargetOutcome

/-!
A target-independent observation of the full two-primary group
and its finite paired quotient.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Selmer Symplectic
open scoped Classical
attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a

structure Record where
  H : Type
  G : Type
  [h : AddCommGroup H]
  [g : AddCommGroup G]
  [finite : Finite G]
  D : Family H G
  primary : Primary H
  pairing : Perfect G QZ

attribute [local instance] Record.h Record.g Record.finite

variable {I : Type} [LinearOrder I] [Fintype I] {q : ℕ} (X : Record)

structure Comparison (Y : Fiber I q) where
  u : Y.G ≃+ X.H
  v : Y.H ≃+ X.G
  commutes : ∀ a, X.D.π (u a) = v (Y.π a)

def attains (A : Type) [AddCommGroup A] (c : ℕ) :=
  Nat.card (Tor X.D.π.ker 1) = 2^c ∧ Nonempty (X.G ≃+ A × A)

theorem attains_of_upper (P : Plan I q) (c : ℕ) (hc : c ≤ 1) (Y : Fiber (Extended I c) q)
    (idn : Comparison X Y) (A : Type) [AddCommGroup A] (e : P.Target ≃+ A)
    (h : ∀ i k, k < i → Y.S.M k i ≡ strict P c k i [MOD 2^q]) :
    attains X A c := by
  let _ : Finite Y.H := Finite.of_equiv _ idn.v.symm.toEquiv
  obtain ⟨hr,⟨g⟩⟩ := final_target P c hc Y (X.pairing.rebase idn.v) h
  have he (x : Y.G) : x ∈ Y.π.ker ↔ idn.u x ∈ X.D.π.ker := by
    change Y.π x = 0 ↔ X.D.π (idn.u x) = 0
    rw [idn.commutes, ← map_zero idn.v, idn.v.injective.eq_iff]
  let f : Y.π.ker ≃+ X.D.π.ker :=
    { toEquiv := Equiv.subtypeEquiv idn.u.toEquiv he
      map_add' := fun x y => Subtype.ext (map_add idn.u x.val y.val) }
  exact ⟨(tor_card f 1).symm.trans hr, ⟨idn.v.symm.trans (g.trans (e.prodCongr e))⟩⟩

theorem attains_level {A : Type} [AddCommGroup A] {c : ℕ} (h : attains X A c)
    {L : ℕ} (hk : ∀ x : A, (2^L : ℕ) • x = 0) :
    Nonempty (Level X.H L ≃+ Full L c × A × A) := by
  obtain ⟨hr,⟨g⟩⟩ := h
  obtain ⟨e⟩ := X.D.level_shape hr L
  let f := (level_prod A L).trans ((level_eq hk).prodCongr (level_eq hk))
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr ((transport g L).trans f))⟩

end Nilsson.Lengths
