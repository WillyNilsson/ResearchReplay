module

public import Nilsson.LengthsDoubling

/-!
Subgroups killed at finite levels and a possibly infinite
extension by a two-divisible kernel.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

def Level (H : Type) [AddCommGroup H] (L : ℕ) : AddSubgroup H where
  carrier := {x | (2^L : ℕ) • x = 0}
  add_mem' := by
    intro x y hx hy
    change (2^L : ℕ) • (x+y) = 0
    rw [smul_add,show (2^L : ℕ) • x = 0 from hx,show (2^L : ℕ) • y = 0 from hy,add_zero]
  zero_mem' := smul_zero _
  neg_mem' := by
    intro x hx
    change (2^L : ℕ) • -x = 0
    rw [smul_neg,show (2^L : ℕ) • x = 0 from hx,neg_zero]

theorem level_killed (L : ℕ) (x : Level H L) : (2^L : ℕ) • x = 0 :=
  Subtype.ext x.property

theorem level_primary (H : Type) [AddCommGroup H] (L : ℕ) :
    Primary (Level H L) := fun x => ⟨L,level_killed _ x⟩

theorem enlarge {j L : ℕ} (hj : j ≤ L) {x : H} (hx : (2^j : ℕ) • x = 0) :
    (2^L : ℕ) • x = 0 := by
  obtain ⟨k,hk⟩ := pow_dvd_pow 2 hj
  rw [hk,mul_comm,mul_smul,hx,smul_zero]

theorem tor_level (H : Type) [AddCommGroup H] (L j : ℕ) :
    Nat.card (Tor (Level H L) j) = Nat.card (Tor H (min L j)) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.val.val,?_⟩
      invFun := fun y => ⟨⟨y.val,enlarge (min_le_left L j) y.property⟩,
        Subtype.ext (enlarge (min_le_right L j) y.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rcases le_total L j with h|h
  · rw [min_eq_left h]
    exact x.val.property
  rw [min_eq_right h]
  exact congrArg Subtype.val x.property

def nested (H : Type) [AddCommGroup H] {j L : ℕ} (hj : j ≤ L) :
    Level H j ≃+ Level (Level H L) j where
  toFun x := ⟨⟨x.val,enlarge hj x.property⟩,Subtype.ext x.property⟩
  invFun y := ⟨y.val.val,congrArg Subtype.val y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def transport (e : H ≃+ G) (j : ℕ) : Level H j ≃+ Level G j where
  toFun x := ⟨e x.val,by
    change (2^j : ℕ) • e x.val = 0
    rw [← map_nsmul,show (2^j : ℕ) • x.val = 0 from x.property,map_zero]⟩
  invFun y := ⟨e.symm y.val,by
    change (2^j : ℕ) • e.symm y.val = 0
    rw [← map_nsmul,show (2^j : ℕ) • y.val = 0 from y.property,map_zero]⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def lower {k : ℕ} (e : Level H k ≃+ Level G k) {j : ℕ} (hj : j ≤ k) :
    Level H j ≃+ Level G j :=
  ((nested H hj).trans (transport e j)).trans (nested G hj).symm

structure Family (H G : Type) [AddCommGroup H] [AddCommGroup G] where
  π : H →+ G
  onto : Function.Surjective π
  half : ∀ x : π.ker, ∃ y : π.ker, (2:ℕ) • y = x

variable (D : Family H G)

theorem Family.divide (j : ℕ) (x : D.π.ker) :
    ∃ y : D.π.ker, (2^j : ℕ) • y = x := by
  induction j generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ j ih =>
    obtain ⟨y,hy⟩ := D.half x
    obtain ⟨z,hz⟩ := ih y
    exact ⟨z,by rw [pow_succ',mul_smul,hz,hy]⟩

theorem Family.level_lift (j : ℕ) (x : Level G j) :
    ∃ y : Level H j, D.π y.val = x.val := by
  obtain ⟨w,hw⟩ := D.onto x.val
  have he : (2^j : ℕ) • w ∈ D.π.ker := by
    rw [AddMonoidHom.mem_ker,map_nsmul,hw]
    exact x.property
  obtain ⟨z,hz⟩ := D.divide j ⟨_,he⟩
  have hv : (2^j : ℕ) • z.val = (2^j : ℕ) • w := congrArg Subtype.val hz
  exact ⟨⟨w-z.val,show (2^j : ℕ) • (w-z.val) = 0 by rw [smul_sub,hv,sub_self]⟩,
    by rw [map_sub,hw,AddMonoidHom.mem_ker.mp z.property,sub_zero]⟩

theorem Family.kernel_card {c : ℕ} (hc : Nat.card (Tor D.π.ker 1) = 2^c) (j : ℕ) :
    Nat.card (Tor D.π.ker j) = 2^(c*j) := by
  let d : Descend D.π.ker D.π.ker := ⟨twice _,D.half,fun _ => Iff.rfl⟩
  induction j with
  | zero => simp [Tor]
  | succ j ih => rw [d.tor_card,ih,hc,Nat.mul_succ,pow_add]

end Nilsson.Lengths
