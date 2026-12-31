module

public import Nilsson.LengthsLevels
public import Nilsson.LengthsSupport

/-!
Exact level counts in the possibly nonsplit two-primary group.
No decomposition of the ambient divisible subgroup is assumed.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

variable (D : Family H G)

def Family.proj (j : ℕ) : Level H j →+ Level G j :=
  AddMonoidHom.mk' (fun x => ⟨D.π x.val,by
    change (2^j : ℕ) • D.π x.val = 0
    rw [← map_nsmul]
    exact (congrArg D.π (show (2^j : ℕ) • x.val = 0 from x.property)).trans (map_zero _)⟩)
    (fun x y => Subtype.ext (map_add D.π x.val y.val))

theorem Family.proj_onto (j : ℕ) : Function.Surjective (D.proj j) := by
  intro x
  obtain ⟨y,hy⟩ := D.level_lift j x
  exact ⟨y,Subtype.ext hy⟩

def Family.kernel_equiv (j : ℕ) : (D.proj j).ker ≃ Level D.π.ker j where
  toFun x := ⟨⟨x.val.val,AddMonoidHom.mem_ker.mpr
    (congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property))⟩,Subtype.ext x.val.property⟩
  invFun y := ⟨⟨y.val.val,congrArg Subtype.val
    (show (2^j : ℕ) • y.val = 0 from y.property)⟩,AddMonoidHom.mem_ker.mpr
    (Subtype.ext (AddMonoidHom.mem_ker.mp y.val.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_fiber {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (q : X →+ Y)
    (hq : Function.Surjective q) : Nat.card X = Nat.card q.ker * Nat.card Y := by
  choose s hs using hq
  let e : X ≃ q.ker × Y :=
    { toFun := fun x => (⟨x - s (q x),by
        rw [AddMonoidHom.mem_ker,map_sub,hs,sub_self]⟩,q x)
      invFun := fun u => u.1.val + s u.2
      left_inv := fun _ => sub_add_cancel _ _
      right_inv := by
        intro u
        have he : q (u.1.val + s u.2) = u.2 := by
          rw [map_add,AddMonoidHom.mem_ker.mp u.1.property,hs,zero_add]
        refine Prod.ext (Subtype.ext ?_) he
        change u.1.val + s u.2 - s (q (u.1.val + s u.2)) = u.1.val
        rw [he,add_sub_cancel_right] }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

theorem Family.level_count {c : ℕ} (hc : Nat.card (Tor D.π.ker 1) = 2^c) (j : ℕ) :
    Nat.card (Tor H j) = 2^(c*j) * Nat.card (Tor G j) := by
  have he := finite_fiber _ (D.proj_onto j)
  rw [Nat.card_congr (D.kernel_equiv j)] at he
  rw [← D.kernel_card hc]
  exact he

theorem Family.finite [Finite G] {c : ℕ} (hc : Nat.card (Tor D.π.ker 1) = 2^c)
    (L : ℕ) : Finite (Level H L) := by
  have hp : 0 < Nat.card (Tor H L) := by
    have _ : Nonempty (Tor G L) := ⟨⟨0,smul_zero _⟩⟩
    rw [D.level_count hc]
    exact Nat.mul_pos (by positivity) Nat.card_pos
  exact Nat.finite_of_card_ne_zero hp.ne'

theorem tor_full (L c j : ℕ) :
    Nat.card (Tor (Full L c) j) = 2^(c * min L j) := by
  simpa only [size,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    tor_product (fun _ : Fin c => L) j

theorem Family.level_shape [Finite G] {c : ℕ} (hc : Nat.card (Tor D.π.ker 1) = 2^c)
    (L : ℕ) : Nonempty (Level H L ≃+ Full L c × Level G L) := by
  have hf := D.finite hc L
  have hp : Primary (Full L c × Level G L) := by
    intro x
    refine ⟨L,Prod.ext ?_ (level_killed _ x.2)⟩
    exact product_killed (fun _ : Fin c => L) (fun _ => le_rfl) x.1
  apply (determine (level_primary H L) hp).mpr
  intro j
  rw [tor_level,D.level_count hc,tor_prod,tor_full,tor_level]

end Nilsson.Lengths
