module

public import Nilsson.LengthsLast
public import Nilsson.LengthsColumns

/-!
Lifting the upper-triangle prescription with at most one final
unpaired vector gives the full finite quotient and the corank.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

variable {I C R : Type} [LinearOrder I] [Fintype I] [AddCommGroup C] [AddCommGroup R]
  {q : ℕ}

abbrev Remaining (d : I → ℕ) (q : ℕ) :=
  Product fun i : {i // d i ≠ q} => d i + 1

def factor (d : I → ℕ) (q : ℕ) :
    Product (fun i => d i+1) ≃+ Full (q+1) (mult d q) × Remaining d q :=
  let Z := fun i => ZMod (2^(d i+1))
  let a := fun i => d i = q
  let e := Equiv.sumCompl a
  let s : Product (fun i => d i+1) ≃+ (∀ i : {i // a i}, Z i.val) × Remaining d q :=
    { toEquiv := (Equiv.piCongrLeft Z e).symm.trans
        (Equiv.sumPiEquivProdPi (fun t => Z (e t)))
      map_add' := fun _ _ => rfl }
  let f := Fintype.equivFin {i // a i}
  let t : (∀ i : {i // a i}, Z i.val) ≃+ ({i // a i} → ZMod (2^(q+1))) :=
    AddEquiv.piCongrRight fun i =>
      (ZMod.ringEquivCongr (show 2^(d i.val+1) = 2^(q+1) by
        rw [show d i.val = q from i.property])).toAddEquiv
  let u : ({i // a i} → ZMod (2^(q+1))) ≃+ Full (q+1) (mult d q) :=
    { toFun := fun x => x ∘ f.symm
      invFun := fun y => y ∘ f
      left_inv := fun x => funext fun i => congrArg x (f.symm_apply_apply i)
      right_inv := fun x => funext fun i => congrArg x (f.apply_symm_apply i)
      map_add' := fun _ _ => rfl }
  s.trans ((t.trans u).prodCongr (AddEquiv.refl _))

variable (S : Selmer.Data I H R C q) (P : Selmer.TailPattern S.M q)

def last_data : Last H q (Remaining P.d q) (mult P.d q) where
  shape := (S.tail_level P).trans (factor P.d q)
  killed := product_killed _ (fun i => lt_of_le_of_ne (P.bound i.val) i.property)

theorem kernel_size (D : Family H G) (h : Finite (Tor H 1)) :
    ∃ r : ℕ, Nat.card (Tor D.π.ker 1) = 2^r := by
  let f : Tor D.π.ker 1 → Tor H 1 := fun x =>
    ⟨x.val.val,congrArg Subtype.val x.property⟩
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z => z.val) he))
  have _ : Finite (Level D.π.ker 1) := Finite.of_injective f hi
  obtain ⟨ι,fi,d,hd,⟨u⟩⟩ := Selmer.cyclic_powers (Level D.π.ker 1) 1 (level_killed _)
  refine ⟨Fintype.card ι,?_⟩
  change Nat.card (Level D.π.ker 1) = _
  rw [← Nat.card_congr u.toEquiv,Nat.card_pi]
  have hz (i : ι) : d i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hd i))
  simp [hz,Nat.card_eq_fintype_card]

include S P in
theorem prescribed [Finite G] (D : Family H G) (hp : Primary H)
    (Q : Perfect G QZ) (h : mult P.d q ≤ 1) :
    Nat.card (Tor D.π.ker 1) = 2^(mult P.d q) ∧
    (∀ x : G, (2^q : ℕ) • x = 0) ∧ Nonempty (G ≃+ Remaining P.d q) := by
  have hf : Finite (Tor H 1) := by
    apply Finite.of_surjective (fun x => (⟨S.base x,S.killed x⟩ : Tor H 1))
    intro x
    obtain ⟨v,hv⟩ := S.spans x.val x.property
    exact ⟨v,Subtype.ext hv⟩
  have hg : Primary G := by
    intro x
    obtain ⟨y,rfl⟩ := D.onto x
    obtain ⟨k,hk⟩ := hp y
    exact ⟨k,by rw [← map_nsmul,hk,map_zero]⟩
  obtain ⟨r,hr⟩ := kernel_size D hf
  obtain ⟨he,hk,hu⟩ := last_invariant hg Q D r hr h (last_data S P)
  exact ⟨hr.trans (by rw [he]),hk,hu⟩

end Nilsson.Lengths
